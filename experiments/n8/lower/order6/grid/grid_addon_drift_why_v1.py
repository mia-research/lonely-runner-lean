"""Rule 10 for grid_addon_drift_v1: for each case with t != t0, is the cascade instant t a grid instant
(6t an integer = +-1 mod 6), is it the gate t = 1/(6 sigma) (R = 1), and which reading blocks the exact-grid
instant t0 under the drift.  Exact (Fraction)."""
import math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
from grid_addon_drift_v1 import grid_t0, dist
for sigma in (F(1, 10), F(1, 20), F(1, 50), F(1, 100)):
    for eps in (F(0), F(1, 1000), F(1, 200), F(1, 50), F(1, 20), F(1, 10)):
        V = [F(1), 1 + sigma, 3 + eps, 4 - eps, 5 + 2 * eps, F(6)]
        rd = sorted(abs(v - 1) for v in V if v != 1); d = rd[0]
        R, w, _ = trace([x / d for x in rd], 6); t = R / (6 * d); t0 = grid_t0(sigma)
        if t == t0: continue
        g = 6 * t; isgrid = g.denominator == 1 and g.numerator % 6 in (1, 5)
        block = [str(v - 1) for v in V[1:] if dist((v - 1) * t0) < F(1, 6)]
        print("sigma %-6s eps %-6s t/t0 = %-10s gate %-5s grid instant %-5s readings blocked at t0: %s" % (
            sigma, eps, t / t0, R == 1, isgrid, block))
