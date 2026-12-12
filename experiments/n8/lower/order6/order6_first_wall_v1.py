"""Check of the colleague note "Order-six AP first-wall cascade split" (relayed 2026-12-13).
(1) Prefix 1 -> 7/e -> 7/d with sole blockers e, d, on box (N) with e > 5: grid check, exact.
(2) At 7/d: c is the only possible blocker, iff 7c > 5d. (3) At 7/c (branch 7c > 5d): blockers among b (iff
7b > 5c) and e (iff 7e > 11c); 7/b > 13/e when both. (4) the three example traces."""
from fractions import Fraction as F
import itertools
n = 6
def blockers(rs, R):
    out = []
    for nm, q in rs:
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append((nm, l, F(n * l + 1) / q))
    return out
def cascade(rs):
    R = F(1); path = [R]
    while True:
        bl = blockers(rs, R)
        if not bl: return path
        R = max(z[2] for z in bl); path.append(R)
grid = lambda lo, hi, m: [lo + (hi - lo) * F(i, m) for i in range(m + 1)]
bad = {k: 0 for k in ('prefix', 'at7d', 'at7c', 'priority')}; tot = 0; tot7c = 0
for b, c, d, e in itertools.product(grid(F(9,5), F(11,5), 8), grid(F(14,5), F(16,5), 8), grid(F(39,10), F(41,10), 8), [F(5) + F(i, 80) for i in range(1, 9)]):
    if not (b <= c <= d <= e): continue
    rs = [('1', F(1)), ('b', b), ('c', c), ('d', d), ('e', e)]; tot += 1
    if [z[0] for z in blockers(rs, F(1))] != ['e'] or [z[0] for z in blockers(rs, 7 / e)] != ['d']: bad['prefix'] += 1
    b7d = [z[0] for z in blockers(rs, 7 / d)]
    if b7d != (['c'] if 7 * c > 5 * d else []): bad['at7d'] += 1
    if 7 * c > 5 * d:
        tot7c += 1
        bl = blockers(rs, 7 / c); names = sorted(z[0] for z in bl)
        exp = sorted((['b'] if 7 * b > 5 * c else []) + (['e'] if 7 * e > 11 * c else []))
        if names != exp: bad['at7c'] += 1
        if names == ['b', 'e'] and not (F(7) / b > F(13) / e): bad['priority'] += 1
print("box (N) with e > 5, grid points:", tot, "| of them on the branch 7c > 5d:", tot7c, "| failures:", bad)
for b, c, d in ((F(2), F(14,5), F(4)), (F(9,5), F(16,5), F(4)), (F(11,5), F(14,5), F(39,10))):
    p = cascade([('1', F(1)), ('b', b), ('c', c), ('d', d), ('e', F(501, 100))])
    print("(b,c,d) = (%s,%s,%s), e = 501/100: %s" % (b, c, d, " -> ".join(str(x) for x in p)))
