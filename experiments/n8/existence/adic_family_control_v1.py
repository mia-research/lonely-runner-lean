"""Controls for adic_family_v1.py.
(1) Firing control: the eight readings 1..8 have no lonely instant at all at 1/8 (pigeonhole), so no k/8^a may pass.
(2) Independent check by Fraction: 2,000 random 7-subsets of [1,30]; the instant k/8^a found by the integer test is
    lonely by circDist computed with Fraction."""
import math, random
from fractions import Fraction as F
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def find(S, n, amax):
    for a in range(1, amax + 1):
        P = n ** a
        for k in range(1, P):
            if all(n ** (a - 1) <= d * k % P <= (n - 1) * n ** (a - 1) for d in S): return F(k, P)
    return None
print("(1) readings 1..8, instants k/8^a, a <= 4:", find(range(1, 9), 8, 4))
random.seed(20261214); bad = 0
for _ in range(2000):
    S = random.sample(range(1, 31), 7); t = find(S, 8, 4)
    if t is None or not all(dist(d * t) >= F(1, 8) for d in S): bad += 1
print("(2) 2,000 random 7-subsets of [1,30]:", bad, "failures of the Fraction check")
