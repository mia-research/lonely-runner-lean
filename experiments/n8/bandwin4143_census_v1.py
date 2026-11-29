#!/usr/bin/env python3
"""bandwin4143_census_v1.py -- the [41,43) window-type per-box census (E992).

The band the E835 pilot certified inline (2,592,513 root boxes recorded only as
an aggregate; 0 leaves at D = 32).  Two passes, streaming:

  pass A: every root (D = 1 box, the complete constant-form search) -- a root
          certifying at D = 1 is ONE piece (the cheap bulk); roots failing the
          D = 1 search are listed for pass B;
  pass B: each D = 1-failing root runs the generalized delta-face decomposition
          (budgeted); its pieces are dumped like every other range's; roots the
          budget binds are recorded FAILED in the manifest (data-side pending).

Outputs (per range name 41_43):
  bandwin4143_41_43_d1_v1.jsonl       D = 1-certified single pieces
  bandwin4143_41_43_refined_v1.jsonl  refined roots' pieces
  bandwin4143_41_43_failed_v1.jsonl   budget/caps failures (honest)
  bandwin4143_41_43_census_v1.json    the census summary + projections

usage: python3 -I bandwin4143_census_v1.py [passA|passB|all]
"""
import itertools
import importlib.util
import json
import os
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))

_spec = importlib.util.spec_from_file_location(
    "bw", os.path.join(HERE, "bandwindow_1723_gen_v1.py"))
bw = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bw)

N7S = (41, 42)


def roots():
    """All sorted-feasible D = 1 roots of [41,43): non-decreasing
    (n2..n6) from [1, n7], n7 in {41, 42}."""
    for n7 in N7S:
        for t in itertools.combinations_with_replacement(range(1, n7 + 1), 5):
            yield (1, list(t) + [n7])


def root_count():
    return sum(1 for _ in roots())


def pass_a_item(item):
    D, n = item
    res = bw.const_search_gen([1] + n, [0] + [1] * 6, 1)
    if res is None:
        return (D, n, None)
    X, Y, laps = res
    return (D, n, {"xn": X.numerator, "xd": X.denominator,
                   "yn": Y.numerator, "yd": Y.denominator,
                   "j": [int(x) for x in laps]})


def pass_b_item(item):
    D, n = item
    st = bw.leaf_state(D, n)
    budget = [0]
    dropped = []
    try:
        pieces = bw.decomp(st, 512, dropped, {}, budget)
    except bw.BudgetExceeded:
        return (D, n, None, "budget", len(dropped))
    if pieces is None:
        return (D, n, None, "caps", len(dropped))
    out = []
    for (Dp, kp, dp) in pieces:
        X, Y, laps = bw.const_search_gen(kp, dp, Dp)
        if X is None:
            return (D, n, None, "piece re-search", len(dropped))
        ok, why = bw.verify_piece(kp, dp, Dp, X, Y, laps)
        if not ok:
            return (D, n, None, f"verify {why}", len(dropped))
        out.append({"D": Dp, "k": list(kp), "w": list(dp),
                    "j": [int(x) for x in laps],
                    "xn": X.numerator, "xd": X.denominator,
                    "yn": Y.numerator, "yd": Y.denominator})
    cok, cwhy = bw.verify_cover(st, pieces, dropped)
    if not cok:
        return (D, n, None, f"cover {cwhy}", len(dropped))
    return (D, n, out, "ok", len(dropped))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    N = root_count()
    print(f"root population: {N}", flush=True)
    refined_path = os.path.join(HERE, "bandwin4143_41_43_refined_roots.txt")
    d1_path = os.path.join(HERE, "bandwin4143_41_43_d1_v1.jsonl")
    sum_path = os.path.join(HERE, "bandwin4143_41_43_census_v1.json")
    if mode in ("passA", "all"):
        t0 = time.time()
        n_d1 = 0
        sigs = {}
        refined = 0
        with open(d1_path, "w") as f1, \
             open(refined_path, "w") as fr, \
             Pool(6) as p:
            for (D, n, rec) in p.imap(pass_a_item, roots(), chunksize=256):
                if rec is None:
                    refined += 1
                    fr.write(f"{D} " + " ".join(map(str, n)) + "\n")
                else:
                    n_d1 += 1
                    sig = (rec["xn"], rec["xd"], rec["yn"], rec["yd"],
                           tuple(rec["j"]))
                    sigs[sig] = sigs.get(sig, 0) + 1
                    f1.write(json.dumps({"D": 1, "k": [1] + n,
                                         "w": [0] + [1] * 6, "j": rec["j"],
                                         "xn": rec["xn"], "xd": rec["xd"],
                                         "yn": rec["yn"], "yd": rec["yd"]})
                             + "\n")
        dt = time.time() - t0
        summary = {"population": N, "d1_certified": n_d1, "refined": refined,
                   "d1_signatures": len(sigs), "passA_seconds": round(dt, 1)}
        json.dump(summary, open(sum_path, "w"))
        print(f"pass A: D=1-certified {n_d1}, refined-remainder {refined}, "
              f"D=1 signatures {len(sigs)}, {dt:.0f}s", flush=True)
    if mode in ("passB", "all"):
        summary = json.load(open(sum_path))
        refined = [l.strip() for l in open(refined_path) if l.strip()]
        items = []
        for l in refined:
            v = [int(x) for x in l.split()]
            items.append((v[0], tuple(v[1:])))
        t0 = time.time()
        n_ok = 0
        n_fail = 0
        fails = {}
        npieces = 0
        sigs = {}
        rf_path = os.path.join(HERE, "bandwin4143_41_43_refined_v1.jsonl")
        fl_path = os.path.join(HERE, "bandwin4143_41_43_failed_v1.jsonl")
        with open(rf_path, "w") as fr, open(fl_path, "w") as ff, \
             Pool(6) as p:
            for (D, n, pieces, why, ndrop) in p.imap(pass_b_item, items,
                                                     chunksize=8):
                if pieces is None:
                    n_fail += 1
                    fails[why] = fails.get(why, 0) + 1
                    ff.write(json.dumps({"D": D, "n": list(n), "why": why,
                                         "dropped": ndrop}) + "\n")
                else:
                    n_ok += 1
                    npieces += len(pieces)
                    for q in pieces:
                        sig = (q["xn"], q["xd"], q["yn"], q["yd"],
                               tuple(q["j"]))
                        sigs[sig] = sigs.get(sig, 0) + 1
                    fr.write(json.dumps({"leafD": D, "leafn": list(n),
                                         "pieces": pieces}) + "\n")
        dt = time.time() - t0
        summary.update({"refined_roots": len(items), "refined_ok": n_ok,
                        "refined_failed": n_fail, "refined_fails": fails,
                        "refined_pieces": npieces,
                        "refined_signatures": len(sigs),
                        "passB_seconds": round(dt, 1)})
        json.dump(summary, open(sum_path, "w"))
        print(f"pass B: refined roots {len(items)}, ok {n_ok}, failed "
              f"{n_fail} {fails}, pieces {npieces}, signatures {len(sigs)}, "
              f"{dt:.0f}s", flush=True)
    summary = json.load(open(sum_path))
    tot_pieces = summary.get("d1_certified", 0) + summary.get("refined_pieces",
                                                              0)
    chunks = (tot_pieces + 127) // 128
    summary["total_pieces"] = tot_pieces
    summary["projected_chunks_128pieces"] = chunks
    json.dump(summary, open(sum_path, "w"))
    print(f"TOTAL pieces {tot_pieces} -> projected chunks {chunks} "
          f"(at <= 128 pieces per chunk)", flush=True)


if __name__ == "__main__":
    main()
