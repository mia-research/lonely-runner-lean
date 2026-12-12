"""Exact cascade from R = 1 (t = 1/n, slowest reading 1) at order n; record the landing R and the
setters. Reading u is in the way at R iff |uR - n l| < 1 for an integer l; it exits at (n l + 1)/u."""
import sys, random
from fractions import Fraction as F
def land(n, rs):
    R = F(1); word = []
    for _ in range(10000):
        best = None; who = None
        for i, u in enumerate(rs):
            v = u * R
            l = round(v / n)
            for ll in (l - 1, l, l + 1):
                if abs(v - n * ll) < 1:
                    e = F(n * ll + 1) / u
                    if best is None or e > best: best, who = e, i
        if best is None: return R, word
        R = best; word.append(who)
    raise RuntimeError("no landing")
if __name__ == "__main__":
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    n = int(sys.argv[1]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    worst = (0, None); slow = 0
    for t in range(N):
        hi = random.choice([2, 4, 8, 16, 40, 100])
        den = random.choice([1, 2, 3, 7, 12, 60, 997])
        rs = sorted([F(1)] + [F(random.randint(den, hi * den), den) for _ in range(n - 2)])
        R, w = land(n, rs)
        if 0 in w: slow += 1
        if R > worst[0]: worst = (R, [str(r) for r in rs], w)
    print("n=%d samples=%d  slowest sets a move: %d  max landing R=%s (=%.4f) at %s word %s" % (n, N, slow, worst[0], float(worst[0]), worst[1], worst[2]))
