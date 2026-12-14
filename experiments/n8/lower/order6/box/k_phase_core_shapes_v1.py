"""E1100: which small unsatisfiable cores close the per-piece 2-SAT of the v5 leaves?
For a leaf (anchor k, candidates n_a) and z-pieces P1 (reading y1), P2 (reading y2) of width 1/32:
E_i = pairs (a, b) with z|n_a - n_b| in [m + 1/4, m + 3/4] for all z in P_i (separated for reading i).
TRIANGLE core: three candidates pairwise separated in E1 and in E2 (each reading blocks <= 1 of 3).
Reports, per case, the number of (leaf, P1, P2) piece pairs and how many have a triangle."""
from fractions import Fraction as F
from math import floor, ceil
from itertools import combinations
import json, sys
R = F(1, 8); Q = F(1, 4); ZP = F(1, 32)
CASES = {"G6P": (2, (F(1), F(9, 4)), (F(2), F(13, 4))), "G6Q": (2, (F(3, 4), F(2)), (F(7, 4), F(3))),
         "G7P": (3, (F(3, 4), F(2)), (F(1), F(9, 4))), "G7Q": (3, (F(1), F(9, 4)), (F(3, 4), F(2))),
         "G8P": (4, (F(7, 4), F(3)), (F(3, 4), F(2))), "G8Q": (4, (F(2), F(13, 4)), (F(1), F(9, 4)))}
def sep(D, z0, z1):
    D = abs(D); a, b = z0 * D, z1 * D; m = floor(a - Q)
    return a >= m + Q and b <= m + 1 - Q
for case, (k0, R1, R2) in CASES.items():
    leaves = json.load(open("k_phase_order8_v5_%s_gate.json" % case))
    pairs = tri = 0; worst = []
    for lf in leaves:
        w0, w1, c0, c1 = map(F, lf[:4]); k = lf[4]; ns = [F(x) for x in lf[5]]
        Z = [(R1[0] / (k + c1), R1[1] / (k + c0)), (R2[0] / (k + c1), R2[1] / (k + c0))]
        T = list(combinations(range(len(ns)), 3))
        good = []
        for zlo, zhi in Z:
            g = []
            for i in range(floor(zlo / ZP), ceil(zhi / ZP)):
                z0, z1 = i * ZP, (i + 1) * ZP
                g.append({t for t in T if all(sep(ns[a] - ns[b], z0, z1) for a, b in combinations(t, 2))})
            good.append(g)
        for g1 in good[0]:
            for g2 in good[1]:
                pairs += 1
                if g1 & g2: tri += 1
    print(case, "piece pairs", pairs, "with a triangle", tri, flush=True)
