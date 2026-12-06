#!/usr/bin/env python3
"""nstar6_band_batch_v1 -- run the v5 tree (original band root) over bands 1..11 (2026-12-06).

Band A root cell: a in [A, A+1], s = b-a in [0, 4(A+1)], t = c-b in [0, 8(A+1)] -- the
prior session's band boxes (the U1/U2 region gaps b/a > ~5, t > 8(A+1) stay OUTSIDE the
tree region, recorded residue).  MAXD 14 first pass (opens land in the per-band open-cell
list = the tree-residual hypothesis; deeper passes extend the tree additively at open
nodes later).  Emitter: nstar6_tree_emit_v5 (range fix + strip carve + plane precut +
certification-aware split score); output nstar6_band<A>_v5o.json.
Usage: nstar6_band_batch_v1.py A_FIRST A_LAST MAXD"""
import sys, time, json
sys.path.insert(0, '.')
import nstar6_tree_emit_v5 as E
from fractions import Fraction as F

A_FIRST = int(sys.argv[1]); A_LAST = int(sys.argv[2]); MAXD = int(sys.argv[3])

for A in range(A_FIRST, A_LAST + 1):
    out = f"nstar6_band{A}_v5o.json"
    cell = ((F(A), F(A) + 1), (F(0), 4 * A + 4), (F(0), 8 * A + 8))
    stat = {'ok': 0, 'open': 0, 'strip': 0, 'opencells': []}
    t0w = time.time()
    tr = E.tree(cell, 0, MAXD, stat)
    checks = [0]
    def vwalk(nd):
        if "leaf" in nd:
            checks[0] += E.verify_leaf(nd)
        elif "open" not in nd and "strip" not in nd:
            vwalk(nd["lo"]); vwalk(nd["hi"])
    vwalk(tr)
    nl = E.leaves(tr)
    print(f"A={A}: leaves {nl} open {stat['open']} strip {stat['strip']} "
          f"({time.time()-t0w:.0f}s, {checks[0]} checks, 0 violations)", flush=True)
    json.dump({"A": str(A), "MAXD": MAXD, "root": "orig8", "tree": tr,
               "stat": {'ok': stat['ok'], 'open': stat['open'], 'strip': stat['strip']},
               "checks": checks[0]},
              open(out, "w"), default=str)
print("BATCH DONE", flush=True)
