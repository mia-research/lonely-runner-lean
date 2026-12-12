"""Exact clear set on [R0, R1] at order n: remove every open zone ((n l - 1)/u, (n l + 1)/u) of every
reading u (R units, t = R/n). Independent of the cascade code."""
import sys
from fractions import Fraction as F
import math
def clear_set(n, rs, R0, R1):
    zones = []
    for u in rs:
        for l in range(0, math.ceil(R1 * u / n) + 2):
            a, b = F(n * l - 1) / u, F(n * l + 1) / u
            if b > R0 and a < R1: zones.append((a, b))
    zones.sort()
    out = []; cur = F(R0)
    for a, b in zones:
        if a >= cur:   # [cur, a] is clear (closed: endpoints of open zones are clear)
            out.append((cur, min(a, F(R1))))
        cur = max(cur, b)
        if cur >= R1: break
    if cur <= R1: out.append((cur, F(R1)))
    return [(a, b) for a, b in out if a <= b and a <= R1]
if __name__ == '__main__':
    rs = [F(1), F(831488, 415909), F(976918, 336759), F(373175, 98278), F(527113, 105318)]
    cs = clear_set(6, rs, F(1), F(15, 2))
    for a, b in cs: print("clear [%s, %s]  ~ [%.5f, %.5f]" % (a, b, float(a), float(b)))
