"""Where does {1, b, c, d} lack a common clear interval of length >= 2/d in [1, 5]? (Then e >= d can block all.)
Sample b in [B, 2B], c = b + dc, d = c + dd with dc, dd in [0, Dmax] (offsets), exact."""
import random, sys
from fractions import Fraction as F
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from order6_clearset_v1 import clear_set
random.seed(11)
B = float(sys.argv[1]); Dmax = float(sys.argv[2]); N = int(sys.argv[3])
bad = []
for _ in range(N):
    b = F(random.uniform(B, 2 * B)).limit_denominator(1000)
    dc = F(random.uniform(0, Dmax)).limit_denominator(100); dd = F(random.uniform(0, Dmax)).limit_denominator(100)
    c = b + dc; d = c + dd
    cs = clear_set(6, [F(1), b, c, d], F(1), F(5))
    L = max((y - x for x, y in cs), default=F(0))
    if L * d < 2: bad.append((float(dc), float(dd), float(L * d), (dc, dd, b)))
print("B=%g offsets<=%g: %d/%d lack a piece of length 2/d" % (B, Dmax, len(bad), N))
for x, y, Ld, ex in sorted(bad):
    print("  c - b = %s (%.3f), d - c = %s (%.3f), b = %s, longest common piece x d = %.4f" % (ex[0], x, ex[1], y, ex[2], Ld))
