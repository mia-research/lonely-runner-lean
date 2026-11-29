#!/usr/bin/env python3
"""bandwin4149_gen_v1.py -- the [41,49] window-type leaf tranche emitter (E992, band-by-band smallest-first).

Mirrors `bandwindow_1723_gen_v1.py`'s engine (imported: leaf loading, the
complete constant-form window search, generalized delta-face dyadic splits,
exact integer re-verification, cover audit) on the four leaf-recorded middle-band files (the [41,43) band has none -- every box certified inline by D<=32 in the E835 pilot; its re-dump is the multi-session remainder)

  frontier_box_dfs_v1_leaves64_{29_31,31_33,33_35,35_37,39_41}.txt
  (966 / 1377 / 1134 / 377 / 340 leaves -- the E847 census inputs),

with two deltas:
  * the per-piece records are DUMPED x24-style (jsonl per range), the per-box
    re-dump E985's ledger owes (the census instruments printed only
    aggregates);
  * the emission targets `Fresh.BandComp`'s h2941 slot shape
    (BandCertData5T | BandSideWindowV) instead of the bare BandWindowType
    form: BandWindowType is BandCertData5T's second disjunct.

[35,37) honesty: the census certified 87 boxes / 3 types and left 290 leaves
uncertified at the cap -- those belong to the band's other certificate types
(plane leaves landed in BandCertDataExt, etc.).  Here every leaf is re-run
through the (more general, delta-split) engine; leaves that certify are
emitted, leaves that do not are counted in the manifest and stay data-side.

usage:
  python3 -I bandwin4149_gen_v1.py certify   # data-side: certify + jsonl + manifest
  python3 -I bandwin4149_gen_v1.py emit      # Lean emission from the jsonl
  python3 -I bandwin4149_gen_v1.py all
"""
import hashlib
import importlib.util
import json
import os
import sys
import time
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FRESH = os.path.join(ROOT, "LonelyRunnerFresh", "Fresh")

_spec = importlib.util.spec_from_file_location(
    "bw1723", os.path.join(HERE, "bandwindow_1723_gen_v1.py"))
bw = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bw)  # guarded by __main__; emits nothing on import

RANGES = [
    ("45_47", "tail_box_dfs_leaves32_45_47.txt"),
    ("43_45", "tail_box_dfs_leaves32_43_45.txt"),
    ("47_49", "tail_box_dfs_leaves32_47_49.txt"),
    ("47_49_D64", "tail_leaves64_47_49.txt"),
]

CHUNK = 128  # leaves per chunk (the BandWindow1723-proven chunk size)


def certify_leaf(item):
    ridx, rname, leaf_idx, D, n = item
    st = bw.leaf_state(D, n)
    budget = [0]
    dropped = []
    try:
        pieces = bw.decomp(st, 512, dropped, {}, budget)
    except bw.BudgetExceeded:
        return {"range": rname, "range_idx": ridx, "leaf": leaf_idx,
                "D": D, "n": list(n), "ok": False, "why": "budget",
                "pieces": []}
    if pieces is None:
        return {"range": rname, "range_idx": ridx, "leaf": leaf_idx,
                "D": D, "n": list(n), "ok": False, "why": "caps",
                "pieces": []}
    out = []
    for pi, (Dp, kp, dp) in enumerate(pieces):
        X, Y, laps = bw.const_search_gen(kp, dp, Dp)
        if X is None:
            return {"range": rname, "range_idx": ridx, "leaf": leaf_idx,
                    "D": D, "n": list(n), "ok": False, "why": "piece re-search",
                    "pieces": []}
        ok, why = bw.verify_piece(kp, dp, Dp, X, Y, laps)
        if not ok:
            return {"range": rname, "range_idx": ridx, "leaf": leaf_idx,
                    "D": D, "n": list(n), "ok": False, "why": f"verify {why}",
                    "pieces": []}
        out.append({"D": Dp, "k": list(kp), "w": list(dp),
                    "j": [int(x) for x in laps],
                    "xn": X.numerator, "xd": X.denominator,
                    "yn": Y.numerator, "yd": Y.denominator,
                    "leaf": leaf_idx, "piece": pi})
    cok, cwhy = bw.verify_cover(st, pieces, dropped)
    if not cok:
        return {"range": rname, "range_idx": ridx, "leaf": leaf_idx,
                "D": D, "n": list(n), "ok": False, "why": f"cover {cwhy}",
                "pieces": []}
    return {"range": rname, "range_idx": ridx, "leaf": leaf_idx, "D": D,
            "n": list(n), "ok": True, "why": "ok", "pieces": out,
            "dropped": len(dropped)}


def certify_range(ridx, rname, infile):
    leaves = bw.load_leaves(os.path.join(HERE, infile))
    items = [(ridx, rname, i, D, n) for i, (D, n) in enumerate(leaves)]
    t0 = time.time()
    with Pool(6) as p:
        res = p.map(certify_leaf, items, chunksize=4)
    dt = time.time() - t0
    ok = [r for r in res if r["ok"]]
    bad = [r for r in res if not r["ok"]]
    npieces = sum(len(r["pieces"]) for r in ok)
    sigs = {(q["xn"], q["xd"], q["yn"], q["yd"], tuple(q["j"]))
            for r in ok for q in r["pieces"]}
    manifest = {
        "range": rname, "infile": infile, "leaves": len(leaves),
        "certified_leaves": len(ok), "failed_leaves": len(bad),
        "failed_why": {w: sum(1 for r in bad if r["why"].startswith(w))
                       for w in {"budget", "caps", "piece re-search",
                                 "verify", "cover"}},
        "pieces": npieces, "distinct_signatures": len(sigs),
        "seconds": round(dt, 1),
        "failed": [{"leaf": r["leaf"], "D": r["D"], "n": r["n"],
                    "why": r["why"]} for r in bad],
    }
    with open(os.path.join(HERE, f"bandwin4149_{rname}_v1.jsonl"), "w") as f:
        for r in ok:
            for q in r["pieces"]:
                q2 = dict(q)
                q2["range"] = rname
                f.write(json.dumps(q2) + "\n")
    with open(os.path.join(HERE, f"bandwin4149_{rname}_manifest_v1.json"),
              "w") as f:
        json.dump(manifest, f)
    print(f"{rname}: leaves {len(leaves)}, certified {len(ok)}, failed "
          f"{len(bad)} {manifest['failed_why']}, pieces {npieces}, "
          f"signatures {len(sigs)}, {dt:.0f}s", flush=True)
    return manifest


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "certify"
    mans = []
    for ridx, (rname, infile) in enumerate(RANGES):
        mans.append(certify_range(ridx, rname, infile))
    tot_l = sum(m["leaves"] for m in mans)
    tot_c = sum(m["certified_leaves"] for m in mans)
    tot_p = sum(m["pieces"] for m in mans)
    tot_s = sum(m["distinct_signatures"] for m in mans)
    print(f"TOTAL: leaves {tot_l}, certified {tot_c}, failed "
          f"{tot_l - tot_c}, pieces {tot_p}, signatures {tot_s}")
    json.dump(mans, open(os.path.join(HERE, "bandwin4149_manifest_v1.json"),
                         "w"))


if __name__ == "__main__":
    main()
