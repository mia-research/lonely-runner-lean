"""Check of the colleague note (second version) section 4, and the order-six witness against the two phi(6)
anchors. Exact Fractions.
(a) near-AP box: 9/5<=b<=11/5, 14/5<=c<=16/5, 39/10<=d<=41/10, 49/10<=e<=51/10; R = 1 if e <= 5, else
    R = 25/e. Checked on a rational grid of the box (corners and interior), all five readings clear.
(b) slice (1,2,3,4,e), 5 < e <= 51/10: the actual cascade's itinerary at many rationals.
(c) the witness: are both anchors (R = 1 and the shifted second anchor R = 25/e) blocked, and by whom."""
from fractions import Fraction as F
import itertools
n = 6
def clear(q, R):
    v = q * R; k = (v - 1) // n
    return n * k + 1 <= v <= n * k + n - 1
def blockers(rs, R):
    out = []
    for q in rs:
        v = q * R
        for l in range(int(v // n) - 1, int(v // n) + 2):
            if n * l - 1 < v < n * l + 1: out.append((q, l, F(n * l + 1) / q))
    return out
def cascade(rs, R=F(1)):
    path = [R]; setters = []
    while True:
        bl = blockers(rs, R)
        if not bl: return path, setters
        nxt = max(bl, key=lambda z: z[2]); setters.append([z[0] for z in bl]); R = nxt[2]; path.append(R)
# (a)
grid = lambda lo, hi, m: [lo + (hi - lo) * F(i, m) for i in range(m + 1)]
bad = 0; tot = 0
for b, c, d, e in itertools.product(grid(F(9,5), F(11,5), 6), grid(F(14,5), F(16,5), 6), grid(F(39,10), F(41,10), 6), grid(F(49,10), F(51,10), 12)):
    R = F(1) if e <= 5 else 25 / e
    tot += 1
    if not (1 <= R < 5 and all(clear(q, R) for q in (F(1), b, c, d, e))): bad += 1
print("(a) near-AP box grid: %d points, %d where the named anchor is not clear" % (tot, bad))
# (b)
words = {}
for e in [F(5) + F(i, 1000) for i in range(1, 101)] + [F(501, 100), F(51, 10)]:
    path, st = cascade([F(1), F(2), F(3), F(4), e])
    words.setdefault(tuple(tuple(s) for s in [[str(x) if x != e else 'e' for x in s] for s in st]), []).append(e)
for w, es in words.items():
    print("(b) blocker sets %s on %d values of e in (5, 51/10]" % (list(w), len(es)))
for e in (F(501, 100), F(51, 10)):
    print("    e = %s: landing %s, moves %d" % (e, cascade([F(1), F(2), F(3), F(4), e])[0][-1], len(cascade([F(1), F(2), F(3), F(4), e])[1])))
# (c)
b, c, d, e = F(2), F(615, 212), F(805, 212), F(996, 199)
rs = [F(1), b, c, d, e]
print("(c) witness: e > 5: %s, so R = 1 is blocked by %s" % (e > 5, [(str(q), l) for q, l, _ in blockers(rs, F(1))]))
R2 = 25 / e
print("    second anchor R = 25/e = %s (%.4f): blockers %s; d*R = %s (%.4f), needs >= 19" % (R2, float(R2), [(str(q), l) for q, l, _ in blockers(rs, R2)], d * R2, float(d * R2)))
print("    d < 19e/25: %s (19e/25 = %s ~ %.4f, d ~ %.4f); d < 39/10: %s" % (d < 19 * e / 25, 19 * e / 25, float(19 * e / 25), float(d), d < F(39, 10)))
