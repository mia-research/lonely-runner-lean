"""Per-lap corollary on the corner wedge gamma <= g0(n), n = 5..10, exact on random rational points (E1094)."""
from fractions import Fraction as F
from math import floor, ceil
import random
random.seed(3)
for n in range(5, 11):
    R = F(1, n); g0 = min(F(2, n - 2), F(n - 2, n + 1), F((n - 2) * (n - 3), n * n - 2 * n - 2))
    clear = lambda x: R <= x - floor(x) <= 1 - R
    bad = N = 0
    for _ in range(3000):
        g = g0 * F(random.randint(1, 1000), 1000); b = g * F(random.randint(0, 1000), 1000); a = g - b
        if a > 1 or b > 1: continue
        N += 1
        for X, c in ((n - a, -a), (n + b, b)):
            m = ceil(1 / (n * g)); w = (c * m) % 1
            tau = F(0) if R <= w <= 1 - R else ((R - w) if w < R else (1 + R - w)) / (2 + c)
            t = m + tau; V = list(range(1, n - 1)) + [n - a, n + b]
            bad += not all(clear((X - y) * t) for y in V if y != X)
    print(f"n={n}: g0={g0}, {N} points, both outsiders lonely at the per-lap witness: failures {bad}")
