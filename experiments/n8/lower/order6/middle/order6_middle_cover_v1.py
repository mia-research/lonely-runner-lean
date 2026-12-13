"""Order six `middle`, bounded offsets: cover (p, D) = (c - b, d - b), 0 <= p <= D <= K, by boxes, each with a
target R* and integers m, m' and a b-phase phi0 in [1, 3] such that, for every b >= B and (p, D) in the box,
R = (6j + phi0)/b with j = ceil((b R* - phi0)/6) lies in [R*, R* + 6/B) and
   6m  + 1 - phi0 <= p0 R*,   p1 (R* + 6/B) <= 6m  + 3 - phi0,
   6m' + 1 - phi0 <= D0 R*,   D1 (R* + 6/B) <= 6m' + 3 - phi0,   1 <= R*,  R* + 8/B <= 5.
Then on [R, R + 2/d]: b in lap j, c in lap j + m, d in lap j + m' are clear (phases in [1, 5]), and an e-clear
instant exists there (2/e <= 2/d).  Exact rationals.  Boxes that still fail at the minimum size are listed.
Usage: K B min_size_den"""
import sys, math
from fractions import Fraction as F
K, B, MS = F(sys.argv[1]), F(sys.argv[2]), int(sys.argv[3])
RGRID = [F(1) + F(i, 80) for i in range(0, 4 * 80 - 1) if F(1) + F(i, 80) + 8 / B <= 5]
def phi_set(lo_coef, hi_coef, Rs):
    """intervals of phi0 in [1,3] with 6m+1-phi0 <= lo_coef*Rs and hi_coef*(Rs+6/B) <= 6m+3-phi0 for some m."""
    a, bb = lo_coef * Rs, hi_coef * (Rs + 6 / B)
    out = []
    for m in range(math.floor((a - 2) / 6) - 1, math.ceil((bb + 2) / 6) + 2):
        lo = max(F(1), 6 * m + 1 - a); hi = min(F(3), 6 * m + 3 - bb)
        if lo <= hi: out.append((lo, hi, m))
    return out
def box_ok(p0, p1, D0, D1):
    for Rs in RGRID:
        for lo1, hi1, m in phi_set(p0, p1, Rs):
            for lo2, hi2, m2 in phi_set(D0, D1, Rs):
                lo, hi = max(lo1, lo2), min(hi1, hi2)
                if lo <= hi: return (Rs, (lo + hi) / 2, m, m2)
    return None
cells, bad = [], []
def rec(p0, p1, D0, D1, depth):
    if p0 > D1: return                      # empty: p <= D
    w = box_ok(p0, p1, D0, D1)
    if w: cells.append((p0, p1, D0, D1, w)); return
    if p1 - p0 <= F(1, MS) and D1 - D0 <= F(1, MS): bad.append((p0, p1, D0, D1)); return
    if D1 - D0 >= p1 - p0:
        mid = (D0 + D1) / 2; rec(p0, p1, D0, mid, depth + 1); rec(p0, p1, mid, D1, depth + 1)
    else:
        mid = (p0 + p1) / 2; rec(p0, mid, D0, D1, depth + 1); rec(mid, p1, D0, D1, depth + 1)
N0 = int(K)
for i in range(N0):
    for k in range(N0):
        rec(F(i), F(i + 1), F(k), F(k + 1), 0)
area = lambda L: sum((c[1] - c[0]) * (c[3] - c[2]) for c in L)
print("K=%s B=%s: %d cells (area %.4f), %d unresolved boxes of side <= 1/%d (area %.5f)" % (K, B, len(cells), float(area(cells)), len(bad), MS, float(area(bad))))
from collections import Counter
print("targets R* used:", len(Counter(c[4][0] for c in cells)))
if bad:
    print("unresolved: p in [%.4f, %.4f], D in [%.4f, %.4f]" % (min(float(x[0]) for x in bad), max(float(x[1]) for x in bad), min(float(x[2]) for x in bad), max(float(x[3]) for x in bad)))
    # clusters
    for x in sorted(bad)[:: max(1, len(bad) // 25)]:
        print("   p [%s, %s]  D [%s, %s]" % x)
