"""ArrangementGridN §13 (moved_grid_addons_lon), exact examples, order six, exact grid (p = 6, D = 0), h = 1.
(1) Three add-ons at separated scales: readings 1/100, 101/10, 7/2 (rho = 1/100, 1/10, 1/2); run lengths
    L = 66, 6, 1 satisfy L rho <= 2/3 and nesting ceil(1/rho_{j+1}) + L_{j+1} <= L_j (10 + 6 <= 66, 2 + 1 <= 6).
    Grid readings 2, 4 (q nonzero mod 6; order six has five readings).  Mtot = 100 + 10 + 2 = 112.  Check: first m <= 112 with
    t = (6m + 1)/6 lonely; and the cascade's first lonely instant.
(2) Two add-ons at one scale, readings 1/2 and 7/2, grid readings 2, 3, 4: no grid instant (6m +- 1)/6 is lonely
    (phases have period 2 in m: checked for m < 4, both branches); the cascade's first lonely instant.
Exact (Fraction).  Readings are relative to the subject; speeds are 1 + reading (no runner at speed 0)."""
import math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def lonely(rd, t): return all(dist(x * t) >= F(1, 6) for x in rd)
def cascade_t(rd):
    d = min(rd); R, w, _ = trace(sorted(x / d for x in rd), 6); return R / (6 * d), len(w)
rd1 = [F(2), F(4), F(1, 100), F(101, 10), F(7, 2)]   # order six: five readings, grid readings 2, 4
ms = [m for m in range(0, 113) if lonely(rd1, F(6 * m + 1, 6))]
print("(1) readings", [str(x) for x in rd1], ": first lonely grid lap m =", ms[0] if ms else None, "(bound 112);",
      "cascade first lonely t =", *cascade_t(rd1))
rd2 = [F(2), F(3), F(4), F(1, 2), F(7, 2)]
g = [(m, s) for m in range(4) for s in (1, -1) if 6 * m + s > 0 and lonely(rd2, F(6 * m + s, 6))]
print("(2) readings", [str(x) for x in rd2], ": lonely grid instants (6m +- 1)/6, m < 4:", g, "; cascade first lonely t =", *cascade_t(rd2))
# Rule 10 for (2): which add-on blocks each grid instant, the phase difference of the two add-ons at grid instants,
# and what the lonely instant 7/18 is.
for m in range(4):
    for s in (1, -1):
        t = F(6 * m + s, 6)
        if t <= 0: continue
        blk = [str(x) for x in rd2 if dist(x * t) < F(1, 6)]
        diff = (F(7, 2) - F(1, 2)) * t - math.floor((F(7, 2) - F(1, 2)) * t)
        print("    t = %-5s blocked by %s; add-on phase difference mod 1 = %s" % (t, blk, diff))
t = F(7, 18)
print("    t = 7/18: distances", [str(dist(x * t)) for x in rd2], "; 7/18 = (6*1 + 1)/(6*3), the lap-1 exit of reading 3")
