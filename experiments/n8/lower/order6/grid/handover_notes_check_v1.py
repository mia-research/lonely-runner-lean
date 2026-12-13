"""Exact checks of the colleague notes of 2026-12-13 'Fresh openings and terminal suffixes' and 'A general handover
calculus' on their fifteen-move tuple (1, 97/40, 73/25, 191/50, 5 + 1/200), with our cascade
(lap_chamber_lp_v1.trace; R = 6x, band of reading a in lap k: R in ((6k-1)/a, (6k+1)/a)).
1. moves and word (reading, lap); 2. fresh opening: at every move R_{r-1} -> R_r, every band active at R_r opened
at or after R_{r-1}; 3. retirement criterion (4) of the calculus note, (n-2) q >= 2p + 1, on each adjacent setter
handover (i, p) -> (j, q), and whether the old setter is clear at the next exit; 4. the limiting tuple F = 5.
Exact (Fraction)."""
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
n = 6; names = ["1", "B", "C", "D", "F"]
A = [F(1), F(97, 40), F(73, 25), F(191, 50), 5 + F(1, 200)]
R, w, states = trace(A, n)
print("tuple", [str(a) for a in A], "landing R =", R, "moves", len(w))
print("word:", " ".join("%s%d" % (names[j], m) for j, m in w))
Rs = [s[0] for s in states]
bad = 0
for r in range(1, len(Rs)):
    lo, x = Rs[r - 1], Rs[r]
    for j, a in enumerate(A):
        k = round(a * x / n)
        if abs(a * x - n * k) < 1:
            L = (n * k - 1) / a
            if L < lo: bad += 1; print("  fresh-opening FAILS at move", r, names[j], k)
print("fresh-opening rule: violations", bad, "over", len(Rs) - 1, "moves")
ok = 0; exc = []
for (i, p), (j, q), y in zip(w, w[1:], Rs[2:]):
    crit = (n - 2) * q >= 2 * p + 1
    ph = A[i] * y; k = round(ph / n); clear = abs(ph - n * k) >= 1
    ok += crit
    if not crit: exc.append("%s%d->%s%d (old setter clear at next exit: %s)" % (names[i], p, names[j], q, clear))
print("criterion (4) holds on %d of %d adjacent handovers; exceptions: %s" % (ok, len(w) - 1, "; ".join(exc)))
R5, w5, _ = trace([F(1), F(97, 40), F(73, 25), F(191, 50), F(5)], n)
print("limiting tuple F = 5: landing R =", R5, "moves", len(w5))
# Rule 10 for the two criterion exceptions: speed ratio old/new, the old setter's reading at the next exit against
# its next band opening 6(p+1) - 1, and the condition on the tuple that keeps it clear.
print("Rule 10, criterion exceptions:")
for (i, p), (j, q), y in zip(w, w[1:], Rs[2:]):
    if (n - 2) * q >= 2 * p + 1: continue
    ph = A[i] * y; opening = n * (p + 1) - 1
    print("  %s%d->%s%d: a_old/a_new = %s (> (n-2)/2 = 2: %s); old reading at next exit %s, next opening %d, margin %s;"
          " clear iff %s * %s < %d, i.e. %s < %s" % (names[i], p, names[j], q, A[i] / A[j], A[i] / A[j] > 2, ph, opening,
          opening - ph, names[i], y, opening, names[i], F(opening) / y))
