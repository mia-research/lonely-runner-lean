"""Shifted three-fast question: readings c=1 <= d <= e (d <= 5c/2, e < 5d), arbitrary start s0 (in units of 1/c).
Exact: first s >= s0 with c s, d s, e s all in closed bands [6k+1, 6k+5]. Report the worst wait s - s0."""
import random, sys
from fractions import Fraction as F
import math
def first_clear(rs, s0, horizon):
    zones = []
    for q in rs:
        for l in range(math.floor((s0 * q - 1) / 6), math.ceil((s0 + horizon) * q / 6) + 2):
            a, b = F(6 * l - 1) / q, F(6 * l + 1) / q
            if b > s0: zones.append((a, b))
    zones.sort(); cur = s0
    for a, b in zones:
        if a >= cur: return cur
        cur = max(cur, b)
    return None
random.seed(int(sys.argv[2])); N = int(sys.argv[1]); worst = F(0); arg = None; none = 0
for _ in range(N):
    d = F(random.uniform(1, 2.5)).limit_denominator(500); e = d * F(random.uniform(1, 5)).limit_denominator(500)
    s0 = F(random.uniform(0, 600)).limit_denominator(1000)
    r = first_clear([F(1), d, e], s0, 120)
    if r is None: none += 1; continue
    if r - s0 > worst: worst = r - s0; arg = (d, e, s0)
print("samples %d, no clear point within 120: %d, worst wait %.3f at d=%s e=%s s0=%s" % (N, none, float(worst), *arg))
