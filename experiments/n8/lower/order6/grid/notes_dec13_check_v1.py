"""Exact checks of the colleague notes of 2026-12-13 (two-coordinate slab; high-speed insertion; integration ledger).
Readings are relative to the subject in units of the subject's d_min unless stated; speeds are C + h*label, C, h > 0
(no runner at speed 0).  Exact (Fraction); first lonely time = the cascade's fixed point (lap_chamber_lp_v1.trace)."""
import math, random
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def first_x(rd, n):
    """first lonely time in the clock x = h t, readings rd in units of h (min reading may differ from 1)."""
    d = min(rd); R, w, _ = trace(sorted(x / d for x in rd), n); return R / (n * d), len(w)
random.seed(20261214)
# (1) Two-coordinate slab, Theorem (8a)/(8b): n >= 7, A_n <= u <= n-1, n-1 < v < n+1, v > u.
bad = 0; cnt = [0, 0]
for n in range(7, 15):
    An = F((n - 3) * (n + 1), n - 1)
    for _ in range(60):
        u = An + (F(n - 1) - An) * F(random.randint(0, 997), 997)
        v = F(n - 1) + 2 * F(random.randint(1, 996), 997)
        if v <= u: continue
        x, mv = first_x([F(j) for j in range(1, n - 2)] + [u, v], n)
        pred = F(n + 1, n) / v if (n + 1) * u <= (n - 1) * v else F(n + 1, n) / u
        pm = 1 if (n + 1) * u <= (n - 1) * v else 2
        cnt[pm - 1] += 1
        if x != pred or mv != pm: bad += 1; print("  slab mismatch", n, u, v, x, pred, mv, pm)
print("(1) slab (8a)/(8b), n = 7..14:", cnt[0], "one-move and", cnt[1], "two-move cases,", bad, "mismatches (time and move count)")
# the note's guarded example: n = 8, u = 11/2, v = 141/20
n, u, v = 8, F(11, 2), F(141, 20)
x2 = F(n + 1, n) / u
print("    n=8 u=11/2 v=141/20: x2 =", x2, "; reading 5 phase", 5 * x2, "dist", dist(5 * x2), "< 1/8:", dist(5 * x2) < F(1, 8),
      "; cascade first x =", *first_x([F(j) for j in range(1, 6)] + [u, v], n))
# (2) High-speed insertion: core of n-2 readings with a time t0 at threshold 1/(n-1); b >= (n-1) A.
#     Check the nearer band edge of b (within 1/(n b)) is lonely at 1/n for all readings.
bad = tot = 0
for n in range(4, 10):
    for _ in range(300):
        core = sorted({F(random.randint(1, 60), random.randint(1, 12)) for _ in range(n - 2)})
        if len(core) < n - 2: continue
        x0, _ = first_x(core, n - 1)          # a lonely time of the core at order n-1 (threshold 1/(n-1))
        A = max(core); b = (n - 1) * A * (1 + F(random.randint(0, 50), 10))
        t = x0
        if dist(b * t) < F(1, n):
            k = math.floor(b * t); f = b * t - k
            t = (k + F(1, n)) / b if f < F(1, n) else (k + 1 - F(1, n)) / b
        tot += 1
        if not (t > 0 and all(dist(a * t) >= F(1, n) for a in core + [b])): bad += 1
print("(2) insertion lemma, n = 4..9:", tot, "cores,", bad, "failures")
# (3) Ledger overlap (A): parity readings h*{1/2,1,2,5/2,3}, d_min = h/2, normalised {1,2,4,5,6} = {1..6} minus {3}.
rd = [F(1, 2), F(1), F(2), F(5, 2), F(3)]
x, mv = first_x(rd, 6)
print("(3) parity n=6: normalised", sorted(r / min(rd) for r in rd), "; first x = h t =", x, "(note: 7/12), moves", mv,
      "; deletion A at r=3: (n+1)/(n(r+1)) =", F(7, 24), "normalised")
# (4) Ledger overlap: deletion r = n-1 is AP core + fast reading d = n: first endpoint time (n+1)/n^2.
print("(4) deletion r = n-1:", [(n, first_x([F(j) for j in range(1, n - 1)] + [F(n)], n)[0] == F(n + 1, n * n)) for n in range(4, 13)])
