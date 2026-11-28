#!/usr/bin/env python3
"""nstar6_margin_falsify_v1 -- exact falsification of the margin-window witness form for the
level-6 fast-interior case (2026-11-29).
The form: for c > 5b, d in [c,5c], take NStarK 5's 1/5-clear witness th0 of {1,a,b}; the margin
window J = th0 +- 1/(30b) is 1/6-clear for {1,a,b}.  The form needs: EVERY valid th0 has a
t in J with c and d both 1/6-clear.  FALSIFIED: 414 of 4000 exact samples in the regime
d/c in [1,5] have a valid th0-component whose every margin window misses the joint (c,d)-clear set.
Example: a=2.7660 b=14.5215 c=111.6703 d=127.3042 (c/b=7.690 d/c=1.140), component (0.424658,0.470567).
So the fast-interior strip (c > 5b) is a generated-cover region at level 6 (4-var point pieces).
"""
from fractions import Fraction as F
import random
Q = F(1, 6)
def blocked(x, lo, hi):
    out = []; m = int((lo * x) // 1) - 2
    while True:
        s, e = (m - Q) / x, (m + Q) / x
        if s > hi: break
        if e > lo: out.append((max(s, lo), min(e, hi)))
        m += 1
    return out
def sub_components(ivs, x):
    out = []
    for (a0, a1) in ivs:
        bl = sorted(blocked(x, a0, a1))
        cur = a0
        for (s, e) in bl:
            if e <= a0 or s >= a1: continue
            if s > cur: out.append((cur, min(s, a1)))
            cur = max(cur, e)
            if cur >= a1: break
        if cur < a1: out.append((cur, a1))
    return [(u, v) for (u, v) in out if v > u]
def cover_gap(a, b, c, d):
    lam = F(1, 30) / b
    R5 = ((F(1,5), F(4,5)), (F(6,5), F(9,5)))
    for (lo, hi) in R5:
        ivs = [(lo, hi)]
        for x in (F(1), a, b): ivs = sub_components(ivs, x)
        for (u0, u1) in ivs:
            base = sub_components(sub_components([(u0 - lam, u1 + lam)], c), d)
            cov = sorted((p - lam, q + lam) for (p, q) in base)
            x0 = u0
            for (p, q) in cov:
                if p > x0: return True, (u0, u1, x0)
                x0 = max(x0, q)
                if x0 >= u1: break
            if x0 < u1: return True, (u0, u1, x0)
    return False, None
random.seed(4242)
bad = 0; tot = 0; ex = None
for _ in range(4000):
    a = F(1) + F(random.randint(0, 1000), 500)
    b = a * (F(10, 10) + F(random.randint(0, 900), 100))
    c = b * (F(50, 10) + F(random.randint(0, 2000), 100))
    d = c * (F(10, 10) + F(random.randint(0, 400), 100))
    tot += 1
    r, info = cover_gap(a, b, c, d)
    if r:
        bad += 1
        if ex is None: ex = (a, b, c, d, info)
print(f"regime d/c in [1,5], c/b in [5,25]: samples {tot}; margin-window FORM falsified at: {bad}")
if ex:
    a, b, c, d, (u0, u1, g) = ex
    print("  ex a=%.4f b=%.4f c=%.4f d=%.4f (c/b=%.3f d/c=%.3f) comp (%.6f,%.6f) gap at %.6f" %
          (float(a), float(b), float(c), float(d), float(c/b), float(d/c), float(u0), float(u1), float(g)))
