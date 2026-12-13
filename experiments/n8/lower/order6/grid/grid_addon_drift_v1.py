"""Owner's example family, subject speed 1: speeds 1, 1 + sigma (add-on), 3 + eps, 4 - eps, 5 + 2 eps, 6 (grid moved
off by eps).  Exact cascade landing (lap_chamber_lp_v1.trace) as an instant t = R / (6 d_min); for comparison the
exact-grid prediction t0 = first (6m +- 1)/6 with the add-on clear (grid_addon_wait_v1).  Exact (Fraction)."""
import math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def grid_t0(sigma):
    m = 0
    while True:
        for s in (-1, 1):
            t = F(6 * m + s, 6)
            if t > 0 and dist(sigma * t) >= F(1, 6): return t
        m += 1
print("%-7s %-7s %-12s %-14s %-10s %-6s" % ("sigma", "eps", "grid t0", "cascade t", "t / t0", "moves"))
for sigma in (F(1, 10), F(1, 20), F(1, 50), F(1, 100)):
    for eps in (F(0), F(1, 1000), F(1, 200), F(1, 50), F(1, 20), F(1, 10)):
        V = [F(1), 1 + sigma, 3 + eps, 4 - eps, 5 + 2 * eps, F(6)]
        rd = sorted(abs(v - 1) for v in V if v != 1); d = rd[0]
        R, w, _ = trace([x / d for x in rd], 6); t = R / (6 * d); t0 = grid_t0(sigma)
        assert all(dist((v - 1) * t) >= F(1, 6) for v in V[1:])
        print("%-7s %-7s %-12s %-14s %-10.4f %-6d" % (sigma, eps, t0, t, float(t / t0), len(w)))
