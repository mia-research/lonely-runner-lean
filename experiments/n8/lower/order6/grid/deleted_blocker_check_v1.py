"""Exact checks of the colleague note of 2026-12-13 'Deleted blocker windows — exact all-order GRID-lift relays',
with our cascade (lap_chamber_lp_v1.trace; R = n x, x the note's normalised time).
Theorem A: A_{n,r} = {1..n} minus r, ceil(n/2) <= r <= n-1: exactly n - r moves, first time (n+1)/(n(r+1)).
Theorem B: A_{n,2}: first time [n(n-1)/2 + 1]/n^2 (n odd), [(n-1)^2 + 1]/[2n(n-1)] (n even);
note's move counts (6,5), (8,10), (10,15), (12,22).  Also: first lonely time for every r in 2..n-1 (orders 4-12),
to show where the two theorems apply.  Exact (Fraction)."""
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
import math
badA = badB = 0; rowsA = rowsB = 0
for n in range(4, 13):
    for r in range(2, n):
        A = [F(j) for j in range(1, n + 1) if j != r]
        R, w, _ = trace(A, n); x = R / n
        if r >= math.ceil(n / 2):
            rowsA += 1
            if len(w) != n - r or x != F(n + 1, n * (r + 1)): badA += 1; print("A FAILS", n, r, len(w), x)
        if r == 2:
            rowsB += 1
            T = F(n * (n - 1) // 2 + 1, n * n) if n % 2 else F((n - 1) ** 2 + 1, 2 * n * (n - 1))
            if x != T: badB += 1; print("B FAILS", n, x, T)
            if n in (6, 8, 10, 12): print("  B: n = %d, moves %d, first time %s" % (n, len(w), x))
print("Theorem A: %d (n, r) pairs, %d failures; Theorem B: %d orders, %d failures" % (rowsA, badA, rowsB, badB))
print("first time x for 3 <= r < ceil(n/2) (covered by neither theorem):")
for n in range(6, 13):
    print("  n = %d:" % n, ", ".join("r=%d: %s (%d moves)" % (r, trace([F(j) for j in range(1, n + 1) if j != r], n)[0] / n,
          len(trace([F(j) for j in range(1, n + 1) if j != r], n)[1])) for r in range(3, math.ceil(n / 2))))
