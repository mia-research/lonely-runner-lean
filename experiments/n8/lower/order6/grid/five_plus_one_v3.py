"""Order six, '5+1' witnesses, v3.  v2 required the four grid residues pairwise distinct mod 5 (global isolation of
the five); isolating the SUBJECT needs only residues nonzero mod 5 (occupancy_iff: lonely iff no runner shares the
subject's slot).  v3 takes the weaker condition and reports, per witness, whether the residues are also distinct.
--- v2 docstring follows ---  v1 was vacuous: a band exit (6l+1)/(6x) is itself an instant k/(6h)
with h = x, so every landing passed.  v2 requires an ORDER-FIVE GRID to explain the other four readings.
Tuple A = (1, b, c, d, e) (Fraction).  For add-on index j, the other four readings r_i must have integers q_i,
pairwise distinct and nonzero mod 5, at a scale h, and an instant t = k/(5h), gcd(k, 5) = 1, 1 <= 6t <= RMAX,
with displacement |r_i - h q_i| * t <= 1/30 for each of the four.  Then each of the four is at distance
>= 1/5 - 1/30 = 1/6 from the integers BECAUSE of the grid (phase = q_i k/5 + displacement).  The add-on
reading A_j is then checked exactly: dist(A_j t, Z) >= 1/6.  Scales tried: h = r_i / q (r_i one of the four,
q = 1..Q), with q_i = round(r_i / h).  All checks exact.  'No witness' means none of this restricted form."""
import sys, random, math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
from five_plus_one_v1 import sample, dist
Q, RMAX = 24, F(11)
def witness(A):
    best = None
    for j in range(5):
        rest = [A[i] for i in range(5) if i != j]
        for Ai in rest:
            for q in range(1, Q + 1):
                h = Ai / q
                qs = [round(r / h) for r in rest]
                res = [x % 5 for x in qs]
                if 0 in res: continue
                distinct = len(set(res)) == 4
                disp = max(abs(r - h * x) for r, x in zip(rest, qs))
                kmax = math.floor(RMAX / 6 * 5 * h)
                for k in range(1, kmax + 1):
                    if k % 5 == 0: continue
                    t = F(k) / (5 * h)
                    if 6 * t < 1: continue
                    if disp * t > F(1, 30): break
                    if dist(A[j] * t) >= F(1, 6):
                        assert all(dist(a * t) >= F(1, 6) for a in A)
                        if best is None or 6 * t < best[0]: best = (6 * t, j, h, k, disp, distinct)
                        break
    return best
if __name__ == "__main__":
    region, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); rows = []
    for _ in range(N):
        A = sample(region, rng)
        if region == 'gap2' and (A[3] - A[1] <= 8 or A[4] >= 5 * A[3]): continue
        if A[4] >= 5 * A[3]: continue
        Rc, w, _ = trace(A, 6); rows.append((A, Rc, witness(A)))
    found = [r for r in rows if r[2]]
    print("region %s seed %d: %d tuples, %d with an order-five grid 5+1 witness (R <= %s, q <= %d)" % (region, seed, len(rows), len(found), RMAX, Q))
    print("  witnesses whose four residues are also pairwise distinct mod 5:", sum(1 for A, Rc, W in found if W[5]))
    byj = {}
    for A, Rc, W in found: byj[W[1]] = byj.get(W[1], 0) + 1
    print("  add-on index (0 = reading 1, 4 = e):", dict(sorted(byj.items())))
    print("  witness R equal to cascade landing: %d; witness R / landing, max: %s" % (
        sum(1 for A, Rc, W in found if W[0] == Rc), max((float(W[0] / Rc) for A, Rc, W in found), default=None)))
    for A, Rc, W in rows[:40]:
        print("  ", [str(x) for x in A], "landing", Rc, "witness", None if not W else (str(W[0]), W[1], str(W[2]), W[3]))
