"""Order six: the small witness to the failure of the slow window (log E1066).
Readings 1, 2, 615/212, 805/212, 996/199 (units of the slowest), R = 6t. Exact Fractions throughout.
(1) the cascade from R = 1, move by move; (2) the exact clear set on [1, 8] (independent of the cascade
code); (3) 2,000 random rational neighbours within 1e-5 per reading: is any clear instant below R = 5?"""
from fractions import Fraction as F
import random
from order6_clearset_v1 import clear_set
rs = [F(1), F(2), F(615, 212), F(805, 212), F(996, 199)]
names = ['1', 'b', 'c', 'd', 'e']; n = 6
R = F(1); step = 0
while True:
    bl = []
    for nm, u in zip(names, rs):
        v = u * R; l = round(v / n)
        for ll in (l - 1, l, l + 1):
            if abs(v - n * ll) < 1: bl.append((F(n * ll + 1) / u, nm, ll))
    print("R = %-12s (%.4f)  in the way: %s" % (R, float(R), [(nm, ll, str(e)) for e, nm, ll in bl]))
    if not bl: break
    R = max(bl)[0]; step += 1
print("moves:", step, " landing:", R)
print("exact clear set on [1, 8]:", [(str(a), str(b)) for a, b in clear_set(n, rs, F(1), F(8))])
random.seed(3); bad = 0
for _ in range(2000):
    q = [F(1)] + [u + F(1, 10**5) * F(random.randint(-100, 100), 100) for u in rs[1:]]
    cs = clear_set(n, sorted(q), F(1), F(8))
    if cs and cs[0][0] >= 5: bad += 1
print("neighbours within 1e-5 with no clear instant in [1, 5): %d of 2000" % bad)
