"""Order 5: every commensurable reading vector, up to a bound, read for local robustness of isolation.

Commensurable readings are h*(K_1..K_4) with positive integers K; the lonely set is periodic in t with
period 1/h, so one period [0, 1) (h = 1) holds every lonely instant. For each multiset
1 <= K_1 <= K_2 <= K_3 <= K_4 <= NMAX with gcd 1:
  - lonely set empty: would contradict order five (counted; expected 0);
  - some lonely component has interior: isolation survives every small change of the speeds [P];
  - every lonely instant a singleton (a WALL): for each singleton, lower pinners L (fraction 1/5) and
    upper pinners U (fraction 4/5). Wall criterion [P]: moving the readings with log-rates
    rho_j = d_j'/d_j, a singleton's word stays lonely to the right iff min_L rho >= max_U rho.
    The wall is robust in every direction IF for each of the 24 strict orders of the four readings
    some singleton has all of L above all of U (ties then follow). (Sufficient only: a 'FAIL' would
    mean the criterion is not met, not that isolation is lost.)
Reports counts, and every wall that fails some direction with its singletons and failing orders.
Also checks the mirror t -> 1 - t: each singleton (L, U) has a singleton (U, L). Exact arithmetic.
"""
from fractions import Fraction as F
import itertools, math, sys, collections

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30


def components(K):
    iv = []
    for d in K:
        for k in range(0, d + 1):
            iv.append((F(5 * k - 1, 5 * d), F(5 * k + 1, 5 * d)))
    iv.sort()
    out, cur = [], F(0)
    for l, r in iv:
        if r <= cur:
            continue
        if l >= cur and cur > 0:
            out.append((cur, l))
        cur = max(cur, r)
    return out  # within (0, 1); t = 1 is blocked


def pin(K, t):
    L = frozenset(j for j, d in enumerate(K) if (d * t) % 1 == F(1, 5))
    U = frozenset(j for j, d in enumerate(K) if (d * t) % 1 == F(4, 5))
    return L, U


def main():
    tally = collections.Counter()
    shapes = collections.Counter()
    mirror_ok = True
    fails = []
    for K in itertools.combinations_with_replacement(range(1, NMAX + 1), 4):
        if math.gcd(*K) != 1:
            continue
        comps = components(K)
        if not comps:
            tally["empty (contradicts order five)"] += 1
            continue
        if any(a < b for a, b in comps):
            tally["interior lonely point: robust in every direction"] += 1
            continue
        sing = [(t, *pin(K, t)) for t, _ in comps]
        S = {(L, U) for _, L, U in sing}
        if any((U, L) not in S for L, U in S):
            mirror_ok = False
        shapes[tuple(sorted((len(L), len(U)) for _, L, U in sing))] += 1
        bad = []
        for order in itertools.permutations(range(4)):
            rank = {j: r for r, j in enumerate(order)}  # larger rank = larger rho
            if not any(min(rank[i] for i in L) > max(rank[j] for j in U) for _, L, U in sing):
                bad.append(order)
        if bad:
            tally["WALL failing some direction"] += 1
            fails.append((K, sing, bad))
        else:
            tally["wall, robust in every direction"] += 1
    print(f"NMAX = {NMAX}")
    for k, v in sorted(tally.items()):
        print(f"  {k}: {v}")
    print(f"  mirror t -> 1-t pairs every singleton (L,U) with (U,L): {mirror_ok}")
    print("  wall singleton shapes (|L|,|U|) per wall:", dict(shapes))
    for K, sing, bad in fails[:40]:
        print(f"  FAIL K={K}: singletons {[(str(t), sorted(L), sorted(U)) for t, L, U in sing]}; "
              f"{len(bad)} failing orders, e.g. rho increasing along {bad[0]}")


if __name__ == "__main__":
    main()
