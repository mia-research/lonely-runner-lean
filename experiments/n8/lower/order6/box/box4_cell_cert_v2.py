"""E1101: run the exact cover box4_cover_v2 for each subject and count leaves by type.  Usage: SUBJECT..."""
import time, sys
from box4_cover_v2 import *
for k in map(int, sys.argv[1:]):
    t0 = time.time(); tr = build(k, [(F(0), F(1))] * D, 0)
    cnt = {"near": 0, "time": 0, "cut": 0, "split": 0}; dmax = [0]
    def col(nd, d):
        cnt[nd[0]] += 1; dmax[0] = max(dmax[0], d)
        if nd[0] == "split":
            for ch in nd[3]: col(ch, d + 1)
    col(tr, 0)
    print("subject", k, "near", cnt["near"], "time", cnt["time"], "cut", cnt["cut"], "leaves", cnt["near"] + cnt["time"] + cnt["cut"],
          "binary splits", cnt["split"], "max depth", dmax[0], "time %.0fs" % (time.time() - t0), flush=True)
