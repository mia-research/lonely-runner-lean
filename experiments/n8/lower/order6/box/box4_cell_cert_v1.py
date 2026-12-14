"""E1101: run the exact cover of box4_cover_v1 for every subject and count leaves by type."""
import time, sys
from box4_cover_v1 import *
tot = 0
for k in range(n):
    t0 = time.time(); tr = build(k, [(F(0), F(1))] * D, 0)
    cnt = {"cell": 0, "cut": 0, "near": 0, "split": 0}; dmax = [0]
    def col(nd, d):
        cnt[nd[0]] += 1; dmax[0] = max(dmax[0], d)
        if nd[0] == "split":
            for ch in nd[3]: col(ch, d + 1)
        if nd[0] == "cut": print("  cut leaf subject", k, "cell", [tuple(map(str, x)) for x in nd[1]], "plane", str(nd[2][0]), [str(a) for a in nd[2][1]], "times", nd[3][0], nd[4][0])
    col(tr, 0); tot += cnt["cell"] + cnt["cut"] + cnt["near"]
    print("subject", k, "cells", cnt["cell"], "cuts", cnt["cut"], "near", cnt["near"], "splits", cnt["split"], "max depth", dmax[0], "time %.0fs" % (time.time() - t0), flush=True)
print("total leaves", tot)
