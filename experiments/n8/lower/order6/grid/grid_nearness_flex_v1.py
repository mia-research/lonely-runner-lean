"""Owner, 2026-12-14: 'Are we sure we are keep the grid flexable.  We are overlaying the most appropriate even if
the ap is something weird like 1.34 gaps?'  v1 (grid_nearness_by_order_v1) restricted the step to h = r_i/q,
q <= 24.  Flexible form, exact: a grid of order p with ANY real step h and drift <= s = 1/p - 1/n gives an instant
t iff every reading's phase r t mod 1 lies within s of a nonzero multiple of 1/p (take h = 1/(p t), k = 1:
q_j = p N_j + m_j).  So the witness set is an intersection of unions of closed intervals in t, computed exactly.
p = n - 1 (for p <= n/2 the arcs cover the whole clear set, so 'grid' would just restate loneliness).
Same samples as v1 (readings, nearest 1, the rest uniform on [1, S(n - 1)], seed 100 + n), 1 <= n t <= RMAX.
Reports: all readings on a grid; 'global' (the residues m_j pairwise distinct); one add-on (one reading only
clear); whether the cascade's landing is itself a flexible grid instant."""
import sys, random, math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
RMAX = F(11)
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def grid_ivs(r, n, p, lo, hi):
    s = F(1, p) - F(1, n); out = []
    for M in range(math.floor((r * lo - s) * p), math.ceil((r * hi + s) * p) + 1):
        if M % p == 0: continue
        a, b = (F(M, p) - s) / r, (F(M, p) + s) / r
        a, b = max(a, lo), min(b, hi)
        if a <= b: out.append((a, b, (M % p,)))
    return out
def clear_ivs(r, n, lo, hi):
    out = []
    for N in range(math.floor(r * lo) - 1, math.ceil(r * hi) + 1):
        a, b = max((N + F(1, n)) / r, lo), min((N + 1 - F(1, n)) / r, hi)
        if a <= b: out.append((a, b, ()))
    return out
def meet(X, Y):
    out = []; i = j = 0
    while i < len(X) and j < len(Y):
        a, b = max(X[i][0], Y[j][0]), min(X[i][1], Y[j][1])
        if a <= b: out.append((a, b, X[i][2] + Y[j][2]))
        if X[i][1] < Y[j][1]: i += 1
        else: j += 1
    return out
def first(A, n, p, addon, need_global=False):
    lo, hi = F(1, n), RMAX / n; best = None
    for j in ([None] if not addon else range(len(A))):
        cur = [(lo, hi, ())]
        for i, r in enumerate(A):
            cur = meet(cur, clear_ivs(r, n, lo, hi) if i == j else grid_ivs(r, n, p, lo, hi))
            if not cur: break
        for a, b, lab in cur:
            if need_global and len(set(lab)) < len(lab): continue
            if best is None or a < best: best = a
            break
    return best
def is_grid_instant(A, n, p, t):
    s = F(1, p) - F(1, n)
    for r in A:
        x = r * t * p; M = round(x)
        if M % p == 0 or abs(x - M) > s * p: return False
    return True
if __name__ == "__main__":
    N, seed, SPREAD = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    print("flexible step, p = n - 1, RMAX = %s, spread %d (n - 1), %d samples per order, seed %d" % (RMAX, SPREAD, N, seed))
    print("%-3s %-9s %-9s %-10s %-18s %-16s" % ("n", "on-grid", "global", "+1 add-on", "landing is grid", "first <= landing"))
    for n in range(4, 10):
        p = n - 1; rng = random.Random(seed * 100 + n); g = gl = a1 = lg = early = 0
        for _ in range(N):
            A = sorted([F(1)] + [F(round(rng.uniform(1, SPREAD * (n - 1)) * 1000), 1000) for _ in range(n - 2)])
            R, w, _ = trace(A, n); tl = R / n
            t0 = first(A, n, p, False); t1 = first(A, n, p, True)
            g += t0 is not None; a1 += t1 is not None
            gl += first(A, n, p, False, True) is not None
            lg += is_grid_instant(A, n, p, tl)
            early += (t1 is not None and t1 <= tl)
        print("%-3d %-9s %-9s %-10s %-18s %-16s" % (n, "%d/%d" % (g, N), "%d/%d" % (gl, N), "%d/%d" % (a1, N), "%d/%d" % (lg, N), "%d/%d" % (early, N)))
