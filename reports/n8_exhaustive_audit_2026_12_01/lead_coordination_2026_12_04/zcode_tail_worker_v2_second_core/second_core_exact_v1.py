#!/usr/bin/env python3
"""Rules: 1,6,7,8,9,13,14,15,18,22.
ZCode tail worker, second core: readings (1,4,5,6,7,18,q), 51 <= q <= 56 (subject 0, offsets
(0,1,4,5,6,7,18,q), speeds a + offset), grid reference q = 51.

Exact check of the derivation in SECOND_CORE_1_4_5_6_7_18_q_v1.md. It evaluates the cascade
(the study's exact function, imported) at eleven rational values of q: the interval ends, the
three thresholds of the derivation, and a neighbour on each side. Not a population, no box.
The thresholds are also re-derived by exact arithmetic below (assertions), not assumed.
Exact rationals only (rule 15). Usage: python3 second_core_exact_v1.py (refuses to overwrite).
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent.parent / "comparable_family_study_2026_12_04"
sys.path.insert(0, str(STUDY))
import study_exact_v1 as st  # noqa: E402

OTHERS = [F(1), F(4), F(5), F(6), F(7), F(18)]


def out_path(name):
    p = HERE / name
    if p.exists():
        raise SystemExit(f"refusing to overwrite {p}")
    return p


def label(x):
    """Fresh.NativeEntryLabels.label: ceiling (x - 7/8)."""
    return st.ceilq(x - F(7, 8))


def opening_scaled(s, r):
    """Scaled labelled opening of reading s at scaled instant R = 8t: (8*label(s*R/8) + 1)/s."""
    return F(8 * label(s * r / 8) + 1) / s


def predicted_moves(q):
    """The derivation's move list: [(R, setters among the seven readings)]."""
    if q <= 55:
        return [(F(1), [])]
    seq = [(F(1), [q]), (F(57) / q, [F(7)]), (F(9, 7), [F(6)]), (F(3, 2), [F(5)]),
           (F(9, 5), [F(4)]), (F(9, 4), [F(7)])]
    if q <= F(945, 17):
        seq.append((F(17, 7), []))
    else:
        seq.append((F(17, 7), [q]))
        seq.append((F(137) / q, []))
    return seq


def predicted_inway(q, r):
    """Readings in the way at R, by the derivation's cases."""
    g = OTHERS + [q]
    return [d for d in g if st.distance(d, r) < F(1, 8)]


def main():
    checks = {}
    # Thresholds re-derived.
    # q in the way at R = 1 iff q/8 > 7 - 1/8.
    assert 8 * (7 - F(1, 8)) == 55
    # q in the way at R = 9/7 iff 9q/56 > 9 - 1/8.
    assert 56 * (9 - F(1, 8)) / 9 == F(497, 9)
    # q in the way at R = 17/7 iff 17q/56 > 17 - 1/8.
    assert 56 * (17 - F(1, 8)) / 17 == F(945, 17)
    checks["thresholds"] = {"R=1": "55", "R=9/7": "497/9", "R=17/7": "945/17"}

    samples = [F(51), F(53), F(55), F(55) + F(1, 1000), F(497, 9), F(497, 9) + F(1, 1000),
               F(111, 2), F(945, 17) - F(1, 1000), F(945, 17), F(945, 17) + F(1, 1000), F(56)]
    results = []
    all_ok = True
    for q in samples:
        g = OTHERS + [q]
        parts = st.full_clear(g)                      # exact clear set in the window
        cas = st.cascade(g, parts)
        trace = cas["cascade"]["trace"] if "cascade" in cas else cas["trace"]
        fix = F(cas["fix"]) if cas["fix"] is not None else None
        moves = []
        for e in trace:
            setters = sorted(F(g[i]) for i in e["setters"]) if e["setters"] else []
            moves.append((F(e["R"]), setters))
        pred = predicted_moves(q)
        ok_seq = (moves == pred)
        ok_fix = (fix == pred[-1][0])
        ok_inway = all(predicted_inway(q, F(e["R"])) == sorted(F(g[i]) for i in e["active_indices"]) for e in trace)
        ok_open = all(
            (not e["setters"]) or all(opening_scaled(F(g[i]), F(e["R"])) == F(e["target"]) for i in e["setters"])
            for e in trace)
        ok_first = (fix == parts[0][0]) if parts else False   # the fix is the first clear instant of the window
        ok = ok_seq and ok_fix and ok_inway and ok_open and ok_first and all(cas["checks"][k] for k in "abcd")
        all_ok = all_ok and ok
        results.append({
            "q": str(q), "q_decimal_is_not_recorded": None,
            "in_way_at_R1": [str(d) for d in predicted_inway(q, F(1))],
            "moves_R": [str(r) for r, _ in moves], "setters": [[str(s) for s in st_] for _, st_ in moves],
            "number_of_moves": cas["steps"], "fix_R": str(fix), "fix_t": str(fix / 8) if fix is not None else None,
            "clear_set_in_window": [[str(a), str(b)] for a, b in parts],
            "matches_derivation_sequence": ok_seq, "fix_matches": ok_fix,
            "readers_in_way_match": ok_inway, "setters_openings_match_label_formula": ok_open,
            "fix_is_first_clear_instant_of_window": ok_first, "recorded_checks_abcd": cas["checks"],
            "ALL_OK": ok,
        })
    checks["samples"] = results
    checks["all_ok"] = all_ok
    with open(out_path("SECOND_CORE_checks_v1.json"), "w") as f:
        json.dump(checks, f, indent=1, default=str)
    for r in results:
        print(r["q"], "| moves", r["number_of_moves"], "| setters", [s for s in r["setters"] if s], "| fix R", r["fix_R"], "| ALL_OK", r["ALL_OK"])
    print("thresholds", checks["thresholds"], "| all_ok", all_ok)


if __name__ == "__main__":
    main()
