"""High-speed cluster probe: readings 1, b, b+d1, b+d2, b+d3 with b large and offsets d_i in [0, D].
For each, exact first clear instant (clear set), and the leading-order prediction: some R in [1,5] where the
points {0, d1 R, d2 R, d3 R} mod 6 have a circular gap >= 2."""
import random, sys
from fractions import Fraction as F
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from order6_clearset_v1 import clear_set
random.seed(5)
B = F(int(sys.argv[1])); D = float(sys.argv[2]); N = int(sys.argv[3])
worst = F(0); over5 = 0
for _ in range(N):
    ds = sorted(F(random.uniform(0, D)).limit_denominator(100) for _ in range(3))
    b = B + F(random.random()).limit_denominator(1000)
    rs = [F(1), b] + [b + d for d in ds]
    cs = clear_set(6, rs, F(1), F(30))
    first = cs[0][0] if cs else None
    if first is None or first >= 5:
        over5 += 1
        if over5 <= 5: print("first clear", first if first is None else float(first), "offsets", [float(d) for d in ds], "b", float(b))
    if first is not None: worst = max(worst, first)
print("b ~ %s, offsets in [0,%g]: %d/%d with no clear instant in [1,5); worst first clear %.4f" % (B, D, over5, N, float(worst)))
