"""High speed, proportional ratios: does {1, b, c, d} have a common clear piece of length >= 2/d in [1, 5]?
(If so, any e >= d has a clear instant there: exists_clear_before_six.)  Exact clear sets.
b log-uniform in [B, 2B]; c = b * r1, d = c * r2 with r1, r2 uniform in [1, Rmax]; also offsets mode (c - b, d - c
uniform in [0, Dmax]) for comparison.  Lists every input without such a piece, with c - b and d - b."""
import random, sys, math
from fractions import Fraction as F
from order6_clearset_v1 import clear_set
B, Rmax, N, seed = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
random.seed(seed); bad = []
for _ in range(N):
    b = F(math.exp(random.uniform(math.log(B), math.log(2 * B)))).limit_denominator(1000)
    c = b * F(random.uniform(1, Rmax)).limit_denominator(10**4); d = c * F(random.uniform(1, Rmax)).limit_denominator(10**4)
    cs = clear_set(6, [F(1), b, c, d], F(1), F(5))
    L = max((y - x for x, y in cs), default=F(0))
    if L * d < 2: bad.append((float(c - b), float(d - b), float(b), float(L * d)))
print("b in [%g, %g], ratios c/b, d/c in [1, %g]: %d of %d without a common piece of length 2/d" % (B, 2 * B, Rmax, len(bad), N))
for p, D, b, Ld in sorted(bad):
    print("  c-b=%.4f d-b=%.4f b=%.2f piece*d=%.4f" % (p, D, b, Ld))
