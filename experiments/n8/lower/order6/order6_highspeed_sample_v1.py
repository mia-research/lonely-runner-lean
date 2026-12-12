import random, sys
from fractions import Fraction as F
from collections import Counter
n = 6
def blockers(rs, R):
    out = []
    for i, q in enumerate(rs):
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append((i, F(n * l + 1) / q))
    return out
def cascade(rs):
    R = F(1); w = []
    while True:
        bl = blockers(rs, R)
        if not bl: return R, w
        i, R = max(bl, key=lambda z: z[1]); w.append(i)
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
lo, hi = float(sys.argv[1]), float(sys.argv[2])
moves = Counter(); maxR = 0; slow = 0; words = set(); N = 3000
for _ in range(N):
    b = F(random.uniform(lo, hi)).limit_denominator(1000)
    r = sorted(F(random.uniform(1, 2)).limit_denominator(1000) for _ in range(3))
    rs = [F(1), b, b * r[0], b * r[1], b * r[2]]
    R, w = cascade(rs)
    moves[len(w)] += 1; maxR = max(maxR, R); slow += (0 in w); words.add(tuple(w))
print("b in [%g,%g], ratios to b in [1,2]: moves distribution %s; max landing %.3f; slowest sets a move %d/%d; distinct words %d" % (
    lo, hi, sorted(moves.items()), float(maxR), slow, N, len(words)))
