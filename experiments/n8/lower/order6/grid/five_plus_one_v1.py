"""Order six, '5+1' witnesses (owner, 2026-12-14: an order-six input as a lower-order arrangement plus one
add-on runner).  Exact (Fraction) search on sampled reading tuples A = (1, b, c, d, e) from the open regions
of ORDER6_PLAN_v4 §3.  For each reading j taken as the add-on, the other four readings plus the subject (at 0)
are tested as a grid: scale h = A_i / q (A_i one of the four, q = 1..Q) and instants t = k/(p h) with
p = 5 (phi(5) grid; slack 1/5 - 1/6) or p = 6 (phi(6) grid with one empty slot), gcd(k, p) = 1, and
R = 6t <= RMAX.  A witness is an instant at which ALL five readings are at distance >= 1/6 from the integers
(checked exactly).  The exact cascade landing (lap_chamber_lp_v1.trace) is printed beside it.
A witness found is exact; 'no witness' means none of this restricted form, not that none exists."""
import sys, random, math
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
Q, RMAX = 12, F(11)
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
def lonely(A, t): return all(dist(a * t) >= F(1, 6) for a in A)
def witness(A):
    best = None
    for j in range(5):
        rest = [A[i] for i in range(5) if i != j]
        for Ai in rest:
            for q in range(1, Q + 1):
                h = Ai / q
                for p in (5, 6):
                    kmax = math.floor(RMAX / 6 * p * h)
                    for k in range(1, kmax + 1):
                        if math.gcd(k, p) != 1: continue
                        t = F(k) / (p * h)
                        if 6 * t < 1: continue
                        if lonely(A, t):
                            if best is None or 6 * t < best[0]: best = (6 * t, j, h, p, k)
                            break
    return best
def rat(x): return F(round(x * 1000), 1000)
def sample(region, rng):
    if region == 'gap1':   # 8 < b < 100, consecutive ratios <= 2
        b = rat(math.exp(rng.uniform(math.log(8), math.log(100))))
        r = [rat(rng.uniform(1, 2)) for _ in range(3)]
    elif region == 'gap2':  # b >= 100, d - b > 8, e < 5d, ratios <= 2
        b = rat(math.exp(rng.uniform(math.log(100), math.log(1000))))
        r = [rat(rng.uniform(1, 2)) for _ in range(3)]
    else:                   # gap3: b <= 8, one consecutive ratio in (2, 5)
        b = rat(math.exp(rng.uniform(0, math.log(8))))
        r = [rat(rng.uniform(1, 2)) for _ in range(3)]; r[rng.randrange(3)] = rat(rng.uniform(2, 5))
    c = b * r[0]; d = c * r[1]; e = d * r[2]
    return [F(1), b, c, d, e]
if __name__ == "__main__":
    region, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); found = 0; worse = 0; rows = []
    for _ in range(N):
        A = sample(region, rng)
        if region == 'gap2' and (A[3] - A[1] <= 8 or A[4] >= 5 * A[3]): continue
        if A[4] >= 5 * A[3]: continue
        Rc, w, _ = trace(A, 6); W = witness(A)
        if W: found += 1
        rows.append((A, Rc, W))
    print("region %s seed %d: %d tuples, %d with a 5+1 grid witness (R <= %s, q <= %d)" % (region, seed, len(rows), found, RMAX, Q))
    byj = {}; byp = {}
    for A, Rc, W in rows:
        if W: byj[W[1]] = byj.get(W[1], 0) + 1; byp[W[3]] = byp.get(W[3], 0) + 1
    print("  add-on reading index of the best witness (0 = reading 1):", dict(sorted(byj.items())), " grid order p:", byp)
    print("  witness R equal to the cascade landing:", sum(1 for A, Rc, W in rows if W and W[0] == Rc))
    for A, Rc, W in rows:
        if not W: print("  NO WITNESS:", [str(x) for x in A], "cascade R =", Rc)
