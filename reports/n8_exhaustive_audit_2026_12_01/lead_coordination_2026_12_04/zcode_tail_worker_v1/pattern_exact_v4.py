#!/usr/bin/env python3
"""Rules: 1,6,7,8,9,13,14,15,18,19,22.
ZCode tail worker, packet 2 of lead_coordination_2026_12_04/GOAL_AND_PROCESS_v2.txt.
Reading script over the delivered run_v1 files of comparable_family_study_2026_12_04.
It imports study_exact_v1's functions and never runs it as a program. No box is
enlarged. The cascade function is called only on the tuples that rule Rc misses
(the rule-8 check of the exceptions; 22 tuples in A, 0 in C), never on a population.

Supersedes pattern_exact_v1.py, v2 and v3 (kept in the superseded_v*_ folders). v3's
blocker rule ignored the next in-the-way interval of a reading already in the way at
R = 1 (785 half-integer rows), and its setter table took the setters of entry n, which
belong to move n+1, as those of move n, dropping the first move. v1 kept the blocker list of the previous row when the first
target was lonely, and counted the Rc misses without recording them. v2 stated the
first target as 1 + 1/dmax with dmax the LARGEST reading in the way at R = 1 and the
in-the-way class as c = 0; both were the root's errors, caught by their own tests
against the definitions (the recorded traces agree with the definitions, not with v2).

[PROVISIONAL: covering] Rules Rc and Rd are length certificates. The claim each
supports is: this tuple has a clear instant in [1,7] ∪ [9,15]. They are tested, not assumed.

Definitions used (scaled instant R = 8t; a reading d is in the way on the open intervals
((8k-1)/d, (8k+1)/d)). The signed class of a reading at R = 1 is c with phase d/8 equal
to c/8 modulo 1, in eighths (integers for lattice 1, half-integers for lattice 1/2).
Root's derivations from the definitions, each tested on every row:
 D1  d is in the way at R = 1 iff |c| < 1.
 D2  the cascade's first target, when some reading is in the way at R = 1, is
     T1 = 1 + tau with tau = max of (1 - c_i)/g_i over the readings in the way at R = 1
     (for integer readings: tau = 1/dmin, the SMALLEST reading in the way, whose opening is the largest).
 D3  a reading i is in the way at T1 iff the centered residue of c_i + g_i*tau modulo 8 has
     absolute value below 1 (its phase at T1 is (c_i + g_i*tau)/8). For |c_i| >= 1 and small tau
     this is its first in-the-way interval after R = 1; tabulated per blocker.
 D4  the first in-the-way interval of a reading after R = 1 is 1 + ((7-c)/g, (9-c)/g) for c >= 1,
     1 + ((-1-c)/g, (1-c)/g) for c <= -1, and ends at 1 + (1-c)/g for |c| < 1.
Exact rationals only (rule 15). Usage: python3 pattern_exact_v4.py (refuses to overwrite).
"""
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent.parent / "comparable_family_study_2026_12_04"
sys.path.insert(0, str(STUDY))
import study_exact_v1 as st  # noqa: E402

WINDOW = st.WINDOW
ONE_EIGHTH = F(1, 8)


def out_path(name):
    p = HERE / name
    if p.exists():
        raise SystemExit(f"refusing to overwrite {p}")
    return p


def lonely(g, r):
    return all(st.distance(d, r) >= ONE_EIGHTH for d in g)


def inway(d, r):
    return st.distance(d, r) < ONE_EIGHTH


def comp_containing(parts, r):
    for a, b in parts:
        if a <= r <= b:
            return (a, b)
    return None


def first_long(parts, thr):
    for c in parts:
        if c[1] - c[0] > thr:
            return c
    return None


def longest(parts):
    return max((b - a for a, b in parts), default=F(0))


def signed_class(h, den):
    """Signed class at R = 1, in eighths: phase g/8 = c/8 mod 1."""
    if den == 1:
        return F(((h + 4) % 8) - 4)
    if den == 2:
        return F(((h + 8) % 16) - 8, 2)
    raise ValueError("denominator not in {1, 2}")


def sgn(x):
    return ("+" if x > 0 else "") + (str(x.numerator) if x.denominator == 1 else str(x))


def read_rows(ds):
    path = STUDY / "run_v1" / f"{ds}_tuples_v1.tsv.gz"
    with gzip.open(path, "rt") as f:
        hdr = f.readline().rstrip("\n").split("\t")
        ix = {k: i for i, k in enumerate(hdr)}
        for line in f:
            yield ix, line.rstrip("\n").split("\t")


def read_traces(ds):
    out = {}
    with open(STUDY / "run_v1" / f"{ds}_cascades_v1.jsonl") as f:
        for line in f:
            d = json.loads(line)
            out[d["index"]] = d
    return out


def bucket(r):
    if r > 1:
        return ">1"
    if r > F(3, 4):
        return "(3/4,1]"
    if r > F(1, 2):
        return "(1/2,3/4]"
    if r > F(1, 4):
        return "(1/4,1/2]"
    return "(0,1/4]"


def process(ds):
    s5cache, s6cache = {}, {}
    rows = []
    S = Counter()
    D = Counter()                      # agreement counts for derivations D1 to D4
    block_signed = Counter()           # Rb misses: sorted signed classes of the readers in the way at T1
    block_single = Counter()           # single-reader blocker: signed class
    block_ordinal = Counter()          # which in-the-way interval of the blocker does it
    block_pair = Counter()             # (signed class, first interval after R = 1 or a later one)
    rc_miss = []
    refutations = []
    rstar_form = Counter()
    grid2 = Counter()
    ratio_at_rstar = Counter()
    notfirst_traced = []
    for ix, c in read_rows(ds):
        idx = int(c[ix["index"]])
        h = [int(c[ix[f"h{i}"]]) for i in range(7)]
        den = int(c[ix["denominator"]])
        g = [F(x, den) for x in h]
        cls = [signed_class(h[i], den) for i in range(7)]
        rstar = F(c[ix["smallest_R"]])
        clen = F(c[ix["clear_length"]])
        S["rows"] += 1

        # D1: in the way at R = 1 iff |c| < 1.
        active1 = [i for i in range(7) if st.active_mod(g[i], F(1))]
        near0 = [i for i in range(7) if abs(cls[i]) < 1]
        D["D1_tested"] += 1
        D["D1_agree"] += int(sorted(active1) == sorted(near0))
        zero = [i for i in range(7) if cls[i] == 0]

        # Grid facts. Integer lattice: isolatedAt_grid_iff at a = 1, d = 1. Half-integer lattice d = 1/2: a = 1 gives R = 2.
        if den == 1:
            grid2["integer_rows_not_isolated_at_any_integer_grid_instant" if zero else "integer_rows_isolated_at_R1_by_isolatedAt_grid_iff"] += 1
        else:
            h0mod8 = [i for i in range(7) if h[i] % 8 == 0]
            alleven = all(x % 2 == 0 for x in h)
            if alleven and not [i for i in range(7) if h[i] % 16 == 0]:
                grid2["half_rows_all_even_isolated_at_R1_by_isolatedAt_grid_iff_d_1"] += 1
            if not h0mod8:
                grid2["half_rows_isolated_at_R2_by_isolatedAt_grid_iff_d_half"] += 1
            else:
                grid2["half_rows_not_isolated_at_any_half_lattice_grid_instant"] += 1
                grid2["  of which all h even (integer lattice)" if alleven else "  of which mixed parity"] += 1
                if alleven and not [i for i in range(7) if h[i] % 16 == 0]:
                    grid2["  all even, and isolated at R1 by the integer-lattice criterion"] += 1

        def first_interval(i):
            """First in-the-way interval of reading i after R = 1, relative to 1 (lo, hi); None if |c| < 1."""
            c, gg = cls[i], g[i]
            if abs(c) < 1:
                return None
            if c >= 1:
                return (7 - c) / gg, (9 - c) / gg
            return (-1 - c) / gg, (1 - c) / gg

        if active1:
            tau = max((1 - cls[i]) / g[i] for i in active1)       # D2: T1 = 1 + tau
            t1 = 1 + tau
            t1_def = max(st.opening(g[i], F(1)) for i in active1)
            D["D2_tested"] += 1
            D["D2_agree"] += int(t1_def == t1)
            setters1 = [i for i in active1 if st.opening(g[i], F(1)) == t1_def]
            actual = [i for i in range(7) if st.active_mod(g[i], t1)]
            def centered(x):
                return ((x + 4) % 8) - 4
            predicted = [i for i in range(7) if abs(centered(cls[i] + g[i] * tau)) < 1]
            D["D3_tested"] += 1
            D["D3_agree"] += int(sorted(actual) == sorted(predicted))
            for i in actual:
                fi = first_interval(i)
                block_ordinal["in the way at R = 1, its next interval" if fi is None else
                                ("first interval after R = 1" if fi[0] < tau < fi[1] else "a later interval")] += 1
                block_pair[(sgn(cls[i]), "first" if fi is not None and fi[0] < tau < fi[1] else "later")] += 1
            D["D4_tested"] += 7
            for i in range(7):
                fi = first_interval(i)
                if fi is None:
                    # In the way at R = 1; its interval ends at 1 + (1 - c)/g and it is not in the way just after.
                    hi = 1 + (1 - cls[i]) / g[i]
                    D["D4_agree"] += int(inway(g[i], F(1)) and not inway(g[i], hi + F(1, 10 ** 6)))
                else:
                    lo, hi = 1 + fi[0], 1 + fi[1]
                    # Midpoint in the way; 1/10^6 outside each end not in the way (intervals are longer
                    # than 2/188, far above 2/10^6); and it is the FIRST: nothing in the way between 1 and lo.
                    first_ok = (lo == 1) or (not any(inway(g[i], 1 + fi[0] * F(k, 50)) for k in range(0, 50)))
                    inside = (inway(g[i], (lo + hi) / 2) and not inway(g[i], lo - F(1, 10 ** 6))
                              and not inway(g[i], hi + F(1, 10 ** 6)) and first_ok)
                    D["D4_agree"] += int(inside)
            dmax = None
            if not actual:
                S["K1_first_target_lonely"] += 1
            else:
                S["K2plus_first_target_blocked"] += 1
                block_signed[tuple(sorted(sgn(cls[i]) for i in actual))] += 1
                if len(actual) == 1:
                    block_single[sgn(cls[actual[0]])] += 1
            S["readers_in_way_at_R1_" + str(len(active1))] += 1
            S["signed_classes_in_way_at_R1:" + ",".join(sorted(sgn(cls[i]) for i in active1))] += 1
        else:
            dmax = None
            t1 = F(1)
            setters1 = []
            actual = []
            predicted = []
            S["K0_no_reader_in_way_at_R1"] += 1
        blockers = actual

        # Slow clear set S5 and rule Rc.
        k5 = (h[1], h[2], h[3], h[4], den)
        if k5 not in s5cache:
            parts = WINDOW
            for d in sorted(set(g[:5])):
                parts = st.intersect_clear(parts, d)
            s5cache[k5] = parts
        s5 = s5cache[k5]
        lam = F(2) / g[5] + F(4) / g[6]
        fl5 = first_long(s5, lam)
        if fl5 is None:
            S["Rc_miss"] += 1
            rc_first = rc_hit = False
            rc_miss.append(idx)
        else:
            rc_first = fl5[0] <= rstar <= fl5[1]
            if rc_first:
                rc_hit = True
                S["Rc_first"] += 1
            else:
                rest = st.intersect_clear(st.intersect_clear([fl5], g[5]), g[6])
                rc_hit = bool(rest)
                S["Rc_hit_later" if rc_hit else "REFUTATION_Rc"] += 1
                if not rc_hit:
                    refutations.append(("Rc", idx))
            S["Rc_hit"] += 1

        # Six-reading clear set S6 and rule Rd.
        k6 = k5 + (h[5],)
        if k6 not in s6cache:
            s6cache[k6] = st.intersect_clear(s5, g[5])
        s6 = s6cache[k6]
        thr6 = F(2) / g[6]
        fl6 = first_long(s6, thr6)
        cstar = comp_containing(s6, rstar)
        lstar = (cstar[1] - cstar[0]) if cstar else F(0)
        if fl6 is None:
            S["Rd_miss_no_long_S6_component"] += 1
            rd_first = rd_hit = False
            refutations.append(("Rd_no_long_component", idx))
        else:
            rd_first = fl6[0] <= rstar <= fl6[1]
            if rd_first:
                rd_hit = True
                S["Rd_first"] += 1
            else:
                rest = st.intersect_clear([fl6], g[6])
                rd_hit = bool(rest)
                S["Rd_hit_later" if rd_hit else "REFUTATION_Rd_LemmaA"] += 1
                if not rd_hit:
                    refutations.append(("Rd_LemmaA", idx))
                else:
                    ratio_at_rstar[bucket(lstar / thr6)] += 1
            S["Rd_hit"] += 1

        # The form of R*: whose opening it is, and whether it is also a boundary of another reading.
        opens = [i for i in range(7) if (g[i] * rstar).denominator == 1 and (g[i] * rstar).numerator % 8 == 1]
        lefts = [i for i in range(7) if (g[i] * rstar).denominator == 1 and (g[i] * rstar).numerator % 8 == 7]
        if rstar == 1:
            rstar_form["R_star_is_1"] += 1
        elif len(opens) >= 1 and not lefts:
            rstar_form[f"opening_only_{min(len(opens), 3)}_readings"] += 1
        elif lefts and not opens:
            rstar_form["boundary_only"] += 1
        else:
            rstar_form["opening_and_boundary"] += 1
        if rstar == 1:
            S["Rstar_equals_1"] += 1
        elif rstar < 7:
            S["Rstar_in_1_7"] += 1
        elif rstar < 9:
            S["Rstar_is_7"] += 1
        else:
            S["Rstar_in_9_15"] += 1
        if lstar > thr6:
            S["Rstar_in_S6_component_longer_than_2_over_g6"] += 1
        else:
            S["Rstar_in_S6_component_not_longer_than_2_over_g6"] += 1
            clear_at = st.intersect_clear([cstar], g[6]) if cstar else []
            piece = comp_containing(clear_at, rstar)
            lclear = (piece[1] - piece[0]) if piece else F(0)
            if lstar == 0:
                ratio_at_rstar["S6 component at R* is a single point"] += 1
            else:
                ratio_at_rstar["clear piece at R* / its S6 component: " + bucket(lclear / lstar)] += 1

        row = dict(dataset=ds, index=idx, h=h, den=den, cls=cls, rstar=rstar, active1=active1, dmax=dmax,
                   t1=t1, setters1=setters1, blockers1=blockers,
                   n5=len(s5), L5=longest(s5), lam=lam, has_long5=fl5 is not None, first_long5=fl5,
                   rc_first=rc_first, rc_hit=rc_hit, n6=len(s6), L6=longest(s6), thr6=thr6,
                   first_long6=fl6, rd_first=rd_first, rd_hit=rd_hit, cstar=cstar, lstar=lstar,
                   slack6=ONE_EIGHTH - st.distance(g[6], rstar), clen=clen, comps7=int(c[ix["components"]]),
                   opens=opens, lefts=lefts)
        rows.append(row)

    return (rows, S, D, block_signed, block_single, rc_miss, refutations, rstar_form, grid2, ratio_at_rstar,
            block_ordinal, block_pair)


def klass(row):
    if not row["active1"]:
        return "K0"
    return "K1" if not row["blockers1"] else "K2plus"


def slow_components(ds, slow_h, den):
    g = [F(x, den) for x in slow_h]
    parts = WINDOW
    for d in sorted(set(g)):
        parts = st.intersect_clear(parts, d)
    return parts


def main():
    summary = {}
    for ds in ("A", "C"):
        (rows, S, D, block_signed, block_single, rc_miss, refutations, rstar_form, grid2,
         ratio_at_rstar, block_ordinal, block_pair) = process(ds)
        byidx = {r["index"]: r for r in rows}
        traces = read_traces(ds)
        T = Counter()
        setter_by_step = Counter()
        setter_idx = Counter()
        first_move = Counter()
        pos5, pos6 = Counter(), Counter()
        t1_agree = 0
        for idx, tr in traces.items():
            row = byidx[idx]
            cas = tr["cascade"]
            fix = F(cas["fix"])
            T["traced"] += 1
            T[f"steps_{cas['steps']}"] += 1
            T["fixed"] += int(cas["status"] == "fixed")
            T["fix_equals_R_star"] += int(fix == row["rstar"])
            T["recorded_checks_abcd_pass"] += int(all(cas["checks"][k] for k in "abcd"))
            trace = cas["trace"]
            for i in trace[0]["setters"]:
                first_move[i] += 1
            if (cas["steps"] >= 1 and F(trace[1]["R"]) == row["t1"]) or (cas["steps"] == 0 and not row["active1"]):
                t1_agree += 1
            for e in trace:                       # entry n = instant after n steps; its setters make move n+1
                for i in e["setters"]:
                    setter_by_step[(min(e["n"] + 1, 6), i)] += 1
                    setter_idx[i] += 1
            fl5 = row["first_long5"]
            pos5["no_long_S5_component" if fl5 is None else ("before" if fix < fl5[0] else ("inside" if fix <= fl5[1] else "after"))] += 1
            fl6 = row["first_long6"]
            pos6["no_long_S6_component" if fl6 is None else ("before" if fix < fl6[0] else ("inside" if fix <= fl6[1] else "after"))] += 1

        cls_all = Counter(klass(r) for r in rows)
        steps_by_class = Counter()
        for idx, tr in traces.items():
            steps_by_class[(klass(byidx[idx]), "steps_" + ("0" if tr["cascade"]["steps"] == 0 else ("1" if tr["cascade"]["steps"] == 1 else "2+")))] += 1

        # Rule-22 records for the Rc misses, with the cascade (rule 8).
        records = []
        new_runs = 0
        for idx in rc_miss:
            row = byidx[idx]
            g = [F(x, row["den"]) for x in row["h"]]
            parts = st.full_clear(g)
            cas = st.cascade(g, parts)
            if idx in traces:
                same = (cas["fix"] == traces[idx]["cascade"]["fix"] and cas["steps"] == traces[idx]["cascade"]["steps"])
            else:
                same = None
                new_runs += 1
            fl6 = row["first_long6"]
            records.append({
                "dataset": ds, "index": idx, "h": row["h"], "den": row["den"], "g": [str(x) for x in g],
                "signed_classes_at_R1": [sgn(c) for c in row["cls"]],
                "slow_tuple_h1_to_h4": row["h"][1:5],
                "longest_S5": str(row["L5"]), "S5_components": row["n5"],
                "two_over_g5_plus_four_over_g6": str(row["lam"]),
                "S6_components": row["n6"], "longest_S6": str(row["L6"]), "two_over_g6": str(row["thr6"]),
                "first_S6_component_longer_than_2_over_g6": [str(fl6[0]), str(fl6[1])] if fl6 else None,
                "R_star": str(row["rstar"]),
                "S6_component_containing_R_star": [str(row["cstar"][0]), str(row["cstar"][1])] if row["cstar"] else None,
                "clear_length": str(row["clen"]), "clear_components": row["comps7"],
                "start_class": klass(row),
                "cascade": cas,
                "already_traced_by_the_study": idx in traces,
                "cascade_here_equals_recorded_trace": same,
            })

        edge = sorted(rows, key=lambda r: (r["clen"], r["index"]))[:200]
        edge_slow = Counter(tuple(r["h"][1:5]) for r in edge)
        edge_slow_parts = {}
        for key in edge_slow:
            slow = [2 if ds == "C" else 1] + list(key)
            edge_slow_parts[str(key)] = [[str(a), str(b)] for a, b in slow_components(ds, slow, rows[0]["den"])]
        edge_rc = Counter("Rc_first" if r["rc_first"] else ("Rc_hit_later" if r["rc_hit"] else "Rc_miss") for r in edge)
        edge_steps = Counter()
        edge_cls = Counter()
        for r in edge:
            edge_cls[klass(r)] += 1
            edge_steps[f"steps_{traces[r['index']]['cascade']['steps']}" if r["index"] in traces else "not_traced"] += 1

        summary[ds] = {
            "counts": dict(sorted(S.items())),
            "derivations_tested": dict(sorted(D.items())),
            "grid_faces": dict(grid2),
            "start_classes_all_rows": dict(cls_all),
            "traced_start_class_by_steps": {f"{k[0]}/{k[1]}": v for k, v in sorted(steps_by_class.items())},
            "Rb_miss_blocker_signed_classes_at_T1": [{"classes": list(k), "count": v} for k, v in block_signed.most_common()],
            "single_blocker_signed_class": dict(block_single),
            "blocker_interval_ordinal": dict(block_ordinal),
            "blocker_class_and_interval": [{"class": k[0], "interval": k[1], "count": v} for k, v in block_pair.most_common()],
            "form_of_R_star": dict(rstar_form),
            "S6_component_at_R_star_length_over_2_over_g6_when_before_first_long_one": dict(ratio_at_rstar),
            "traced": dict(sorted(T.items())),
            "traced_T1_by_definition_equals_recorded_second_instant": t1_agree,
            "traced_fix_position_relative_to_first_long_S5_component": dict(pos5),
            "traced_fix_position_relative_to_first_long_S6_component": dict(pos6),
            "setter_index_total": {str(k): v for k, v in sorted(setter_idx.items())},
            "first_move_setter_index": {str(k): v for k, v in sorted(first_move.items())},
            "moves_total": sum(setter_idx.values()),
            "setter_by_step_and_index": [{"step": k[0], "index": k[1], "count": v} for k, v in sorted(setter_by_step.items())],
            "edge_200_smallest_clear_length": {
                "slow_tuples": [{"h1_to_h4": list(k), "count": v} for k, v in edge_slow.most_common()],
                "slow_clear_components_of_those_tuples": edge_slow_parts,
                "smallest_and_largest_clear_length_in_the_group": [str(edge[0]["clen"]), str(edge[-1]["clen"])],
                "Rc_status": dict(edge_rc), "start_classes": dict(edge_cls), "cascade_steps": dict(sorted(edge_steps.items()))},
            "refutations": refutations,
            "Rc_misses": {"count": len(rc_miss), "indices": rc_miss,
                          "cascade_runs_made_here": new_runs,
                          "start_classes": dict(Counter(r["start_class"] for r in records)),
                          "slow_tuples": {str(k): v for k, v in Counter(tuple(r["slow_tuple_h1_to_h4"]) for r in records).items()},
                          "all_fixed": all(r["cascade"]["status"] == "fixed" for r in records),
                          "steps": dict(Counter(str(r["cascade"]["steps"]) for r in records))},
        }
        with gzip.open(out_path(f"PATTERN_rows_{ds}_v4.tsv.gz"), "wt") as f:
            f.write("\t".join(["dataset", "index", "h0", "h1", "h2", "h3", "h4", "h5", "h6", "den",
                               "signed_classes_at_1", "start_class", "dmax", "T1", "setters_at_1", "blockers_at_T1",
                               "R_star", "form", "n5", "L5", "lam", "has_long5", "Rc_first", "Rc_hit",
                               "n6", "L6", "two_over_g6", "Rd_first", "Rd_hit",
                               "S6_at_R_star_lo", "S6_at_R_star_hi", "its_length", "slack_g6_at_R_star",
                               "clear_length", "clear_components"]) + "\n")
            for r in rows:
                f.write("\t".join([str(x) for x in [
                    r["dataset"], r["index"], *r["h"], r["den"], ",".join(sgn(c) for c in r["cls"]), klass(r),
                    r["dmax"] if r["dmax"] is not None else "", r["t1"], ",".join(str(i) for i in r["setters1"]),
                    ",".join(str(i) for i in r["blockers1"]), r["rstar"],
                    ("open" if r["opens"] else "") + ("+boundary" if r["lefts"] else "") if r["rstar"] != 1 else "is_1",
                    r["n5"], r["L5"], r["lam"], int(r["has_long5"]), int(r["rc_first"]), int(r["rc_hit"]),
                    r["n6"], r["L6"], r["thr6"], int(r["rd_first"]), int(r["rd_hit"]),
                    r["cstar"][0] if r["cstar"] else "", r["cstar"][1] if r["cstar"] else "", r["lstar"],
                    r["slack6"], r["clen"], r["comps7"]]]) + "\n")
        with open(out_path(f"PATTERN_Rc_misses_{ds}_v4.json"), "w") as f:
            json.dump(records, f, indent=1)
    with open(out_path("PATTERN_summary_v4.json"), "w") as f:
        json.dump(summary, f, indent=1, default=str)
    for ds in ("A", "C"):
        s = summary[ds]
        for k, v in s.items():
            print(ds, k, json.dumps(v, default=str)[:1800])


if __name__ == "__main__":
    main()
