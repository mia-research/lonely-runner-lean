"""Owner's example 2026-12-14, speeds (1, 11/10, 3, 4, 5, 6): exact cascade landing for each subject (readings
over the subject's d_min), and for subject 1 the grid instants t = m + 1/6, m + 5/6 checked exactly."""
from fractions import Fraction as F
import math
from lap_chamber_lp_v1 import trace
V = [F(1), F(11, 10), F(3), F(4), F(5), F(6)]
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
for s in V:
    rd = sorted(abs(v - s) for v in V if v != s); d = rd[0]
    R, w, _ = trace([x / d for x in rd], 6)
    print("subject %-5s d_min %-5s readings %-28s landing R = %s, moves %d" % (s, d, [str(x / d) for x in rd], R, len(w)))
first = None
for m in range(0, 10):
    for u in (F(1, 6), F(5, 6)):
        t = m + u
        grid = all(dist((v - 1) * t) >= F(1, 6) for v in V[2:])
        addon = dist(F(1, 10) * t) >= F(1, 6)
        if grid and addon and first is None: first = t
        assert grid
print("subject 1: every t = m + 1/6, m + 5/6 (m < 10) clears 2, 3, 4, 5; first also clearing 1/10: t =", first,
      ", R = 6 t / 10 =", 6 * first / 10)
