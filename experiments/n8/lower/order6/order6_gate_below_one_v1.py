"""Rule 10 for the gate check's exceptions with readings below 1 (order6_notes_check_v2, first run).
Claim tested: in every exception the setter (largest exit) is a reading q < 1, whose open zone has width 2/q > 2."""
import random
from fractions import Fraction as F
n = 6
def blockers(rs, R):
    out = []
    for q in rs:
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append((q, l, F(n * l + 1) / q))
    return out
random.seed(2); ex1 = ex2 = 0; s1 = s2 = 0
for _ in range(20000):
    rs = [F(1)] + sorted(F(random.randint(100, 4000), 1000) for _ in range(4))
    x = F(random.randint(1000, 5000), 1000); bl = blockers(rs, x)
    if bl:
        y, z = max((b[2], b[0]) for b in bl)
        if y > 5 and not (5 < y < 7): ex1 += 1; s1 += z < 1
    s = F(5) + F(random.randint(1, 10**6), 10**6) * (F(77, 13) - 5)
    bl = blockers(rs, s); y, z = max((b[2], b[0]) for b in bl)
    if y != 7: ex2 += 1; s2 += z < 1
print("crossings past 7: %d, setter below 1 in %d | states in (5,77/13] not moving to 7: %d, setter below 1 in %d" % (ex1, s1, ex2, s2))
