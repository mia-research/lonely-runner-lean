"""Largest first-isolation lap count by order n (search only; landings exact rationals).
Order n: n - 1 readings 1 = a_1 <= ... in units of d_min, R = n t d_min, reading x blocks at R iff
|x R - n l| < 1 (exit (n l + 1)/x); cascade from R = 1 to the first lonely instant.  Laps of the
closest runner = R / n.  Local search from random starts (near the AP 1..n-1 and ratio <= 2),
readings rounded to denominator 10^6."""
import random, sys
from fractions import Fraction as F

def land(r, n, cap=2000):
    R = F(1)
    for mv in range(cap):
        bl = []
        for x in r:
            l = round(x * R / n)
            if abs(x * R - n * l) < 1: bl.append((n * l + 1) / x)
        if not bl: return R, mv
        R = max(bl)
    return None, cap

def q6(x): return F(round(x * 10**6), 10**6)

def climb(r, n, pr, steps):
    cur = sorted(q6(x) for x in r); cur = [F(1)] + cur[1:]
    curR = land(cur, n)[0] or F(0)
    for s in range(steps):
        sz = 0.03 * (0.0001 / 0.03) ** (s / steps)
        cand = sorted([F(1)] + [q6(max(1.0, float(x) * (1 + pr.uniform(-sz, sz)))) for x in cur[1:]])
        if len(set(cand)) < len(cand): continue
        R, _ = land(cand, n)
        if R is not None and R >= curR: cur, curR = cand, R
    return curR, cur

if __name__ == "__main__":
    for n in (3, 4, 5, 6, 7):
        pr = random.Random(100 + n); res = []
        for i in range(120):
            if i % 2: s = [1] + [k + pr.uniform(-0.6, 0.6) for k in range(2, n)]
            else:
                s = [1.0]
                for _ in range(n - 2): s.append(s[-1] * pr.uniform(1, 2))
            res.append(climb(s, n, pr, 500))
        res.sort(key=lambda x: -x[0]); R, r = res[0]
        R2 = sorted({round(float(x[0]), 4) for x in res}, reverse=True)[:5]
        print(f"n={n}: largest R {float(R):.6f}  laps R/n {float(R)/n:.6f}  ({land(r, n)[1]} moves)"
              f"  readings {[round(float(x), 5) for x in r]}  | top distinct R {R2}", flush=True)
