"""Exact checks of four colleague notes (relayed 2026-12-13): gate crossing, slow-gate overtakers,
post-gate selectors, three-fast bootstrap. Fractions only."""
from fractions import Fraction as F
import random, math
from order6_clearset_v1 import clear_set
n = 6
def blockers(rs, R):
    out = []
    for nm, q in rs:
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append((nm, l, F(n * l + 1) / q))
    return out
def cascade(rs, R=F(1), cap=200):
    path = [(R, [])]
    for _ in range(cap):
        bl = blockers(rs, R)
        if not bl: return path
        R = max(z[2] for z in bl); path[-1] = (path[-1][0], [z[0] for z in bl]); path.append((R, []))
    return None
named = lambda v: list(zip(['1', 'b', 'c', 'd', 'e'], v))
# Note A section 3: both anchors and the gate blocked, landing 13/3
v = [F(1), F(2), F(3), F(37, 10), F(501, 100)]
p = cascade(named(v))
print("A3 trace:", " -> ".join("%s%s" % (r, "" if not s else "{" + ",".join(s) + "}") for r, s in p))
e = v[4]; A = 25 / e
print("   R=1 blockers", [z[0] for z in blockers(named(v), F(1))], "| 25/e blockers", [z[0] for z in blockers(named(v), A)], "| R=5 blockers", [z[0] for z in blockers(named(v), F(5))])
# Note B: gate theorem at order six, random check. (1) a move from x <= 5 with F(x) > 5 lands in (5, 7).
# (2) every state s in (5, 77/13] maps to 7. (4) first crossing with setter in lap >= 2, or lap 1 with q >= 13/11, goes next to 7.
random.seed(2); bad1 = bad2 = bad4 = 0; n1 = n2 = n4 = 0
for _ in range(20000):
    q = sorted(F(random.randint(1000, 40000), 1000) for _ in range(4))   # readings >= 1, as the note assumes
    rs = named([F(1)] + q)
    x = F(random.randint(1000, 5000), 1000)
    bl = blockers(rs, x)
    if bl:
        y = max(z[2] for z in bl)
        if y > 5: n1 += 1; bad1 += not (5 < y < 7)
        if 5 < y < 7:
            n4 += 1
            setter = max(bl, key=lambda z: z[2])
            if not (setter[1] == 1 and dict(rs)[setter[0]] < F(13, 11)):
                bl2 = blockers(rs, y); bad4 += (max(z[2] for z in bl2) != 7)
    s = F(5) + F(random.randint(1, 10**6), 10**6) * (F(77, 13) - 5)
    bl = blockers(rs, s); n2 += 1; bad2 += (max(z[2] for z in bl) != 7)
print("B gate: (1) crossings %d, outside (5,7): %d | (2) states in (5,77/13]: %d, not to 7: %d | (4) shallow first crossings %d, next not 7: %d" % (n1, bad1, n2, bad2, n4, bad4))
print("   T_{6,1} =", F(7) * F(11, 13), "; overtaker example q=37/20 at s=6: blockers", blockers(named([F(1), F(37, 20)]), F(6)))
# Note C: cone (4)-(5) at the E1066 witness
b, c, d, e = F(2), F(615, 212), F(805, 212), F(996, 199)
c4 = 13 <= 7 * b <= 17 and 19 <= 7 * c <= 23 and 25 <= 7 * d <= 29 and 35 < 7 * e < 37
c5 = 7 <= 37 / e <= 11 and 13 * e <= 37 * b <= 17 * e and 19 * e <= 37 * c <= 23 * e and 25 * e <= 37 * d <= 29 * e
print("C cone (4):", c4, "(5):", c5)
# Note D section 2: (1,1,12,38/3,40/3): J = [14/5,16/5] fully blocked; R = 13/12 lonely
v = [F(1), F(1), F(12), F(38, 3), F(40, 3)]
print("D2 clear set of all five within J:", clear_set(n, v, F(14, 5), F(16, 5)), "| clear set on [1,5):", [(str(a), str(b_)) for a, b_ in clear_set(n, v, F(1), F(5))][:4])
# Note D bootstrap (1): random inputs with c >= 25b, 1/d+1/e < 1/c: some clear R in [1,5)
random.seed(4); bad = 0; N = 3000
for _ in range(N):
    b = F(random.randint(1000, 5000), 1000); c = b * F(random.randint(25000, 60000), 1000)
    d = c * F(random.randint(1000, 6000), 1000); e = d * F(random.randint(1000, 4900), 1000)
    if not (1 / d + 1 / e < 1 / c): continue
    cs = clear_set(n, [F(1), b, c, d, e], F(1), F(5))
    bad += not any(a < 5 for a, _ in cs)
print("D bootstrap sample: %d inputs without a clear instant in [1,5)" % bad)
