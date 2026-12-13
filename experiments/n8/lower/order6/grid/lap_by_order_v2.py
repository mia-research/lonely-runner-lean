"""Largest first-isolation lap count by order n = 3..12, equal effort per order (search only;
landings exact rationals).  Same model as lap_by_order_v1.  Starts: near the AP 1..n-1, ratio <= 2,
and the top reading just above n - 1 (the shape of every extreme in v1).  Also reports, at the
largest, the final setter, its lap l (setter * R = n l + 1) and phi(n)/n."""
import random, sys, math
from fractions import Fraction as F
from lap_by_order_v1 import land, climb

def phi(n): return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)

def word(r, n):
    R = F(1); w = []
    while True:
        bl = [((n * round(x * R / n) + 1) / x, x, round(x * R / n)) for x in r if abs(x * R - n * round(x * R / n)) < 1]
        if not bl: return R, w
        ex, x, l = max(bl); w.append((x, l)); R = ex

if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1:]] or list(range(3, 13))
    for n in ns:
        pr = random.Random(1000 + n); res = []
        for i in range(210):
            m = i % 3
            if m == 0: s = [1] + [k + pr.uniform(-0.6, 0.6) for k in range(2, n)]
            elif m == 1:
                s = [1.0]
                for _ in range(n - 2): s.append(s[-1] * pr.uniform(1, 2))
            else: s = [1] + sorted(pr.uniform(1.2, n - 1) for _ in range(n - 3)) + [n - 1 + pr.uniform(0, 0.05)]
            res.append(climb(s, n, pr, 800))
        res.sort(key=lambda x: -x[0]); R, r = res[0]
        _, w = word(r, n); x, l = w[-1]
        top = sorted({round(float(a[0]) / n, 4) for a in res}, reverse=True)[:4]
        print(f"n={n:>2} phi/n={phi(n)}/{n}={phi(n)/n:.3f}  largest laps {float(R)/n:.6f} (R {float(R):.6f}, {len(w)} moves)"
              f"  last setter {float(x):.5f} lap {l}  top {float(r[-1]):.5f}  readings {[round(float(a), 4) for a in r]}"
              f"  | top distinct laps {top}", flush=True)
