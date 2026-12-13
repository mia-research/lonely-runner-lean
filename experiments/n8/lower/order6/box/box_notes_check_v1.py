"""Exact checks of the two 2026-12-13 box notes, and of a per-lap core-clear lemma (E1094).
Box: speeds 1..n-2, A = n - a, B = n + b, 0 <= a, b <= 1, gamma = a + b > 0.  All arithmetic is Fraction."""
from fractions import Fraction as F
from math import floor
import random

def clear(x, n):
    f = x - floor(x)
    return F(1, n) <= f <= 1 - F(1, n)

def lonely(speeds, i, t, n):
    return all(clear((speeds[i] - speeds[j]) * t, n) for j in range(len(speeds)) if j != i)

random.seed(1)
def rnd(den=97):
    return F(random.randint(0, den), den)

# Note 1, section 1 (n = 6): core subjects 2, 3, 4 at 1/6; subject 1 by the three-way partition
bad = 0; N = 0
for _ in range(4000):
    d, e = rnd(), rnd()
    if d == 1 and e == 0: continue
    V = [1, 2, 3, 4, 5 + d, 6 + e]; N += 1
    for i in (1, 2, 3):
        bad += not lonely(V, i, F(1, 6), 6)
    t1 = F(4, 15) if d >= F(3, 8) else (F(3, 5) if e >= F(5, 18) else F(5, 6))
    bad += not lonely(V, 0, t1, 6)
print(f"note 1 s1: {N} random rational (delta, eps) points, core subjects failing: {bad}")

# Note 1, section 2: two-outsider first-gate cone, n = 5..10
bad = 0; N = 0
for n in range(5, 11):
    for _ in range(1500):
        d, e = rnd(), rnd()
        if not (d <= F(n - 2, n - 1) * e) or 1 + e - d <= 0: continue
        V = list(range(1, n - 1)) + [n - 1 + d, n + e]; g = 1 + e - d; N += 1
        bad += not lonely(V, n - 1, 1 / (n * g), n)
        dA = min(1 + d, g); bad += not lonely(V, n - 2, 1 / (n * dA), n)
print(f"note 1 s2 cone: {N} points in the cone, n = 5..10, failures: {bad}")

# Note 2: near-collision wedge, n = 5..12
bad = 0; N = 0
for n in range(5, 13):
    for _ in range(800):
        g = F(random.randint(1, 400), 400 * n)          # 0 < g <= 1/n
        a = g * F(random.randint(0, 100), 100); b = g - a
        lim = g / (1 + n * g)
        if a > lim or b > lim: continue
        V = list(range(1, n - 1)) + [n - a, n + b]; r = F(1, n); N += 1
        kA = -floor(-(r / g - r)); kB = -floor(-(r / g - (1 - r)))
        bad += not lonely(V, n - 2, kA + r, n)
        bad += not lonely(V, n - 1, kB + 1 - r, n)
        for i in range(1, n - 3): bad += not lonely(V, i, r, n)
        bad += not lonely(V, 0, F(1, n - 2), n)
print(f"note 2 wedge: {N} points, n = 5..12, failures: {bad}")

# Per-lap core-clear lemma.  Readings of B to the core: k + b, k = 2..n-1; of A: k - a, k = 2..n-1.
# Lap start offset w (the common phase of the core readings at an integer time), drift c per unit time
# (c = +b for B, c = -a for A).  Witness inside the lap:
#   w in [1/n, 1-1/n]: tau = 0;  w < 1/n: tau = (1/n - w)/(2 + c);  w > 1-1/n: tau = (1 + 1/n - w)/(2 + c).
def witness(w, c, n):
    r = F(1, n)
    if r <= w <= 1 - r: return F(0)
    return ((r - w) if w < r else (1 + r - w)) / (2 + c)

bad = []; N = 0; taumax = {}
for n in range(5, 13):
    for c in [F(i, 60) for i in range(0, 61)] + [-F(i, 60) for i in range(1, 61) if F(i, 60) <= F(2, n - 2)]:
        for wn in range(0, 240):
            w = F(wn, 240); tau = witness(w, c, n); N += 1
            if not all(clear(k * tau + w + c * tau, n) for k in range(2, n)): bad.append((n, c, w))
            taumax[(n, c >= 0)] = max(taumax.get((n, c >= 0), 0), tau)
print(f"per-lap lemma: {N} (n, drift, offset) cases, n = 5..12, B-drift 0..1 and A-drift down to -2/(n-2): failures {len(bad)}")
print("   largest witness tau, B side / A side:", {n: (str(taumax[(n, True)]), str(taumax[(n, False)])) for n in range(5, 13)})
# where A fails when its drift is beyond 2/(n-2)
fl = []
for n in range(5, 13):
    c = -(F(2, n - 2) + F(1, 100)); w = 1 - F(1, n) + F(1, 10**6)
    fl.append((n, all(clear(k * witness(w, c, n) + w + c * witness(w, c, n), n) for k in range(2, n))))
print("   A just past a = 2/(n-2), offset just above 1-1/n, witness still clear:", fl)
