"""Order 5: the owner's route, tested. Start at a phi(5) global isolation (nearest primitive start at
scale A, end subject), move the readings along the straight path to the target, and follow the
global instant's isolation through word relays: does it reach the target?

Readings x(lam) = (1 - lam) P0 + lam T (first reading 1 throughout). Time bound R <= HI = 4A (the
window holding the global instants R = A u, u = 1..4). For a lap word m, its lam-set with a clear
time R <= HI is one interval (linear inequalities: (5m_i+1) x_j <= (5m_j+4) x_i, and
(5m_i+1) <= HI x_i). Frontier: r = furthest lam reached by a global word feasible at lam = 0; at r,
list every lonely component (R <= HI) of x(r), take its word's lam-interval, move r to the largest
right end. Stops at 1 (reached) or when no word lonely at r extends past r (a gap).
Reports, per target: reached at some A <= 4, the smallest number of words used, and gaps.
Exact Fractions.
"""
from fractions import Fraction as F
import math, sys, collections
from order5_displacement_paths_v1 import pick
from order5_global_starts_v1 import nearest_global
from order5_swallow_example_v1 import comps

N = 5


def lam_interval(P0, T, m, HI):
    xs = [(F(1), F(0))] + [(p, t - p) for p, t in zip(P0, T)]  # x = a + b lam
    lo, hi = F(0), F(1)
    cons = []
    for i, (ai, bi) in enumerate(xs):
        for j, (aj, bj) in enumerate(xs):
            A, B = 5 * m[j] + 4, 5 * m[i] + 1      # A x_i - B x_j >= 0
            cons.append((A * ai - B * aj, A * bi - B * bj))
        cons.append((HI * ai - (5 * m[i] + 1), HI * bi))
    for a, b in cons:
        if b == 0:
            if a < 0:
                return None
        elif b > 0:
            lo = max(lo, -a / b)
        else:
            hi = min(hi, -a / b)
    return (lo, hi) if lo <= hi else None


def words_at(xs, HI):
    out = set()
    for L, U in comps(xs, F(1), HI):
        mid = (L + U) / 2
        out.add(tuple(math.floor(x * mid / N) for x in xs))
    return out


def relay(P0, T, A):
    HI = F(4 * A)
    xs0 = [F(1)] + P0
    glob = [tuple(math.floor(x * A * u / N) for x in xs0) for u in (1, 2, 3, 4)]
    r, used = None, []
    for m in glob:
        iv = lam_interval(P0, T, m, HI)
        if iv and iv[0] == 0 and (r is None or iv[1] > r):
            r, best = iv[1], m
    if r is None:
        return False, 0, F(0)
    used.append(best)
    while r < 1:
        xs = [F(1)] + [(1 - r) * p + r * t for p, t in zip(P0, T)]
        nr, nm = r, None
        for m in words_at(xs, HI):
            iv = lam_interval(P0, T, m, HI)
            if iv and iv[0] <= r and iv[1] > nr:
                nr, nm = iv[1], m
        if nm is None:
            return False, len(used), r
        r = nr
        used.append(nm)
    return True, len(used), r


def main():
    tally = collections.Counter()
    for w, t, Rstar, word in pick(8, 8):
        t = list(t)
        res = []
        for A in range(1, 5):
            dist, P0 = nearest_global(t, A)
            ok, k, r = relay(P0, t, A)
            res.append((A, ok, k, r))
        reached = [x for x in res if x[1]]
        if reached:
            kmin = min(x[2] for x in reached)
            tally[f"reached, fewest words {kmin}"] += 1
        else:
            tally["not reached at any A <= 4"] += 1
            print(f"NOT REACHED {w} target {[str(x) for x in t]}: "
                  f"{[(A, k, str(r)) for A, ok, k, r in res]}")
        tally[f"A=1 {'reached' if res[0][1] else 'gap'}"] += 1
        multi = [x for x in reached if x[2] > 1]
        if multi and not any(x[2] == 1 for x in reached):
            print(f"relay needed {w} target {[str(x) for x in t]}: "
                  f"{[(A, ok, k) for A, ok, k, r in res]}")
    T = [F(5), F(1088, 91), F(106282, 4277)]
    for A in range(1, 5):
        dist, P0 = nearest_global(T, A)
        print("b=5 target, A=%d:" % A, relay(P0, T, A))
    for k, v in sorted(tally.items()):
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
