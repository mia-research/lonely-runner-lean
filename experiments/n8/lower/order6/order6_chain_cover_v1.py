"""Which inputs do the chain cones cover?  Exact rational tests of the linear conditions (no cascade).
A direct:   lc = 2/d + 4/e <= 4/c,  lb = 2/c + 4/d + 8/e <= 4/b,  2/b + 2 lb <= 4
B lift{1,b}: 1/(5b) >= 1/c + 2/d + 4/e  and  2/d + 4/e <= 4/c
C lift{1,b,c}: 1/(5c) >= 1/d + 2/e
D e >= 5d (six_high_fast);  S b <= 25/24 (six_slow_end);  T trees b <= 8, ratios <= 2;
W width (six_wide_high / six_wide_low)."""
import random, sys, math
from fractions import Fraction as F
def cones(b, c, d, e):
    out = set()
    lc = 2 / d + 4 / e; lb = 2 / c + 4 / d + 8 / e
    if lc <= 4 / c and lb <= 4 / b and 2 / b + 2 * lb <= 4: out.add('A')
    if 1 / (5 * b) >= 1 / c + 2 / d + 4 / e and lc <= 4 / c: out.add('B')
    if 1 / (5 * c) >= 1 / d + 2 / e: out.add('C')
    if e >= 5 * d: out.add('D')
    if b <= F(25, 24): out.add('S')
    if b <= 8 and c <= 2 * b and d <= 2 * c and e <= 2 * d: out.add('T')
    if 5 * c <= 2 * d and ((b >= F(5, 2) and 5 * b <= 2 * c) or (10 / c <= 5 / b - 1)): out.add('W')
    return out
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
lg = lambda lo, hi: F(math.exp(random.uniform(math.log(lo), math.log(hi)))).limit_denominator(10**6)
for bmax, rmax in ((8, 2), (8, 50), (1000, 50), (10**6, 50), (10**6, 3)):
    N = 20000; unc = []
    for _ in range(N):
        b = lg(1, bmax); c = b * lg(1, rmax); d = c * lg(1, rmax); e = d * lg(1, rmax)
        if not cones(b, c, d, e): unc.append((b, c / b, d / c, e / d))
    print("b log-uniform in [1, %g], ratios log-uniform in [1, %g]: %d of %d uncovered" % (bmax, rmax, len(unc), N))
    if unc:
        mx = [max(float(t[i]) for t in unc) for i in range(4)]; mn = [min(float(t[i]) for t in unc) for i in range(4)]
        print("   uncovered ranges: b [%.3f, %.1f], c/b [%.3f, %.3f], d/c [%.3f, %.3f], e/d [%.3f, %.3f]" % (mn[0], mx[0], mn[1], mx[1], mn[2], mx[2], mn[3], mx[3]))
# Shape of the uncovered set: which consecutive ratios exceed 2?
print("\nUncovered inputs by which consecutive ratios exceed 2 (b log-uniform in [1, 8] and [1, 1e6], ratios in [1, 50])")
for bmax in (8, 10**6):
    from collections import Counter
    cnt = Counter(); N = 20000; tot = 0
    for _ in range(N):
        b = lg(1, bmax); c = b * lg(1, 50); d = c * lg(1, 50); e = d * lg(1, 50)
        if not cones(b, c, d, e):
            tot += 1; cnt[("c/b>2" if c > 2 * b else "c/b<=2") + "," + ("d/c>2" if d > 2 * c else "d/c<=2") + "," + ("e/d>2" if e > 2 * d else "e/d<=2")] += 1
    print("  b in [1, %g]: %d uncovered; %s" % (bmax, tot, dict(sorted(cnt.items()))))
