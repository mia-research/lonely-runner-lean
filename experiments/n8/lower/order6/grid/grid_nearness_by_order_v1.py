"""Owner, 2026-12-14: 'As n increases, it becomes harder and harder for arrangements not to be near grid global
isolations because you are adding runner between the slowest and fastest.'  Exact test by order n.
Sample: the subject's n - 1 readings, the nearest = 1, the others uniform on [1, S(n)] (rounded to denominator
1000), S(n) = SPREAD * (n - 1): runners added between the slowest and the fastest reading.
A located grid witness of order p (p = n - 1, slack 1/p - 1/n): scale h = r_i / q (r_i a reading, q <= Q), every
reading r_j = h q_j + delta_j with q_j nonzero mod p (subject-only) -- 'global' if also pairwise distinct --,
and an instant t = k/(p h), gcd(k, p) = 1, 1 <= n t <= RMAX, with max |delta_j| t <= 1/p - 1/n.  ALL readings on
the grid (no add-on).  Also: the same with one add-on (one reading off the grid, checked clear exactly).
Exact (Fraction).  'No witness' means none of this restricted form."""
import sys, random, math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
Q, RMAX = 24, F(11)
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def witness(A, n, addon):
    p = n - 1; slack = F(1, p) - F(1, n); found = None
    for j in (range(len(A)) if addon else [None]):
        rest = [A[i] for i in range(len(A)) if i != j]
        for Ai in rest:
            for q in range(1, Q + 1):
                h = Ai / q; qs = [round(r / h) for r in rest]
                if any(x % p == 0 for x in qs): continue
                glob = len(set(x % p for x in qs)) == len(qs)
                disp = max(abs(r - h * x) for r, x in zip(rest, qs))
                for k in range(1, math.floor(RMAX / n * p * h) + 1):
                    if math.gcd(k, p) != 1: continue
                    t = F(k) / (p * h)
                    if n * t < 1: continue
                    if disp * t > slack: break
                    if j is None or dist(A[j] * t) >= F(1, n):
                        assert all(dist(a * t) >= F(1, n) for a in A)
                        if found is None or n * t < found[0]: found = (n * t, glob)
                        break
    return found
if __name__ == "__main__":
    N, seed, SPREAD = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    print("Q = %d, RMAX = %s, spread %d (n - 1), %d samples per order, seed %d" % (Q, RMAX, SPREAD, N, seed))
    print("%-3s %-10s %-10s %-10s %-12s %-12s" % ("n", "on-grid", "global", "+1 add-on", "at landing", "max landing R"))
    for n in range(4, 10):
        rng = random.Random(seed * 100 + n); g = gl = a1 = atl = 0; maxR = F(0)
        for _ in range(N):
            A = sorted([F(1)] + [F(round(rng.uniform(1, SPREAD * (n - 1)) * 1000), 1000) for _ in range(n - 2)])
            R, w, _ = trace(A, n); maxR = max(maxR, R)
            W0 = witness(A, n, False); W1 = W0 or witness(A, n, True)
            g += W0 is not None; gl += bool(W0 and W0[1]); a1 += W1 is not None
            atl += bool(W1 and W1[0] == R)
        print("%-3d %-10s %-10s %-10s %-12s %-12.4f" % (n, "%d/%d" % (g, N), "%d/%d" % (gl, N), "%d/%d" % (a1, N), "%d/%d" % (atl, N), float(maxR)))
