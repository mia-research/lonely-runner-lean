#!/usr/bin/env python3
"""Rules: 1,5,7,8,13,15,18,21,22.

One fixed-core exact QF_LRA feasibility check. A SAT model is checked by
the source interval routine. The script stops at the feasibility result.
"""

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from runpy import run_path


DIRECTORY = Path(__file__).resolve().parent
STUDY = DIRECTORY.parent.parent / "comparable_family_study_2026_12_04" / "study_exact_v1.py"
QUERY = DIRECTORY / "QUERY_v2.smt2"
RESULT = DIRECTORY / "RESULT_v2.json"
CORE = tuple(Fraction(d) for d in (1, 3, 4, 5, 7))
TIMEOUT_MS = 60_000


def zone_intervals(reciprocal, largest_lap):
    return [(reciprocal * (8 * lap - 1), reciprocal * (8 * lap + 1))
            for lap in range(1, largest_lap + 1)]


def in_open_union(z3, point, intervals):
    return z3.Or(*(z3.And(left < point, point < right) for left, right in intervals))


def in_closed_union(z3, point, intervals):
    return z3.Or(*(z3.And(left <= point, point <= right) for left, right in intervals))


def add_coverage_constraints(z3, solver, cells, p_zones, q_zones):
    """[PROVISIONAL: covering] Supports exact fixed-core noBand membership."""
    for left, _ in cells:
        solver.add(in_open_union(z3, left, p_zones + q_zones))

    for zones, other_zones in ((p_zones, q_zones), (q_zones, p_zones)):
        for _, right in zones:
            solver.add(z3.Implies(in_closed_union(z3, right, cells),
                                  in_open_union(z3, right, other_zones)))


def literal_guards(g):
    return {
        "pin": g[0] == 1,
        "monotone": all(a <= b for a, b in zip(g, g[1:])),
        "top_above_51": 51 < g[6],
        "sixth_above_17": 17 < g[5],
        "three_comparable": 3 * g[4] < 25 * g[3],
        "two_comparable": g[5] < 6 * g[4],
        "last_comparable": g[6] < 7 * g[5],
        "top_comparable": g[6] < 27 * g[4],
        "fourth_comparable": g[6] < 75 * g[3],
    }


def serialize_intervals(intervals):
    return [[str(left), str(right)] for left, right in intervals]


def verify_model(z3, model, x, y, full_clear):
    values = (model.eval(x), model.eval(y))
    if not all(z3.is_rational_value(value) for value in values):
        return {"verified": False, "reason": "Model did not yield two rational reciprocals"}

    x_exact, y_exact = (Fraction(value.numerator_as_long(), value.denominator_as_long())
                        for value in values)
    if x_exact <= 0 or y_exact <= 0:
        return {"verified": False, "reason": "Model reciprocals were not both positive"}

    p, q = 1 / x_exact, 1 / y_exact
    g = CORE + (p, q)
    guards = literal_guards(g)
    clear_cells = full_clear(g)
    return {
        "verified": all(guards.values()) and not clear_cells,
        "x": str(x_exact),
        "y": str(y_exact),
        "p": str(p),
        "q": str(q),
        "g": [str(d) for d in g],
        "literal_guards": guards,
        "original_full_clear": serialize_intervals(clear_cells),
    }


def main():
    if QUERY.exists() or RESULT.exists():
        raise FileExistsError("Existing query or result record prevents a repeat run")

    environment = json.loads((DIRECTORY / "ENVIRONMENT_v1.json").read_text(encoding="utf-8"))
    if Path(sys.prefix).resolve() != Path(environment["python"]).parent.parent.resolve():
        raise RuntimeError("Use the isolated Python recorded in ENVIRONMENT_v1.json")
    sys.dont_write_bytecode = True
    import z3

    study = run_path(str(STUDY), run_name="q80_feasibility_interval_source")
    cells = study["WINDOW"]
    for reading in CORE:
        cells = study["intersect_clear"](cells, reading)

    x, y = z3.Reals("x y")
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=TIMEOUT_MS)
    solver.add(z3.RealVal("1/42") < x, x < z3.RealVal("1/17"),
               z3.RealVal("1/189") < y, y < z3.RealVal("1/51"), x < 7 * y)
    cell_constants = [(z3.RealVal(str(a)), z3.RealVal(str(b))) for a, b in cells]
    add_coverage_constraints(z3, solver, cell_constants, zone_intervals(x, 78), zone_intervals(y, 354))

    query_text = (f"(set-logic QF_LRA)\n(set-option :timeout {TIMEOUT_MS})\n"
                  f"{solver.sexpr()}\n(check-sat)\n")
    query_bytes = query_text.encode("utf-8")
    with QUERY.open("xb") as handle:
        handle.write(query_bytes)

    outcome = solver.check()
    record = {
        "status": str(outcome),
        "solver_status": str(outcome),
        "check_count": 1,
        "solver_version": z3.get_full_version(),
        "solver_timeout_ms": TIMEOUT_MS,
        "logic": "QF_LRA",
        "scope": "noBand feasibility for (1,3,4,5,7,p,q) with the original strict guards",
        "slow_clear_cells": serialize_intervals(cells),
        "query_sha256": hashlib.sha256(query_bytes).hexdigest(),
        "source_study_sha256": hashlib.sha256(STUDY.read_bytes()).hexdigest(),
    }
    if outcome == z3.sat:
        verification = verify_model(z3, solver.model(), x, y, study["full_clear"])
        record["verification"] = verification
        if not verification["verified"]:
            record["status"] = "verification_failed"
    elif outcome == z3.unknown:
        record["reason_unknown"] = solver.reason_unknown()

    with RESULT.open("x", encoding="utf-8") as handle:
        json.dump(record, handle, indent=2)
        handle.write("\n")
    print(f"{record['status']} | {RESULT}")
    return 1 if record["status"] == "verification_failed" else 0


if __name__ == "__main__":
    sys.exit(main())
