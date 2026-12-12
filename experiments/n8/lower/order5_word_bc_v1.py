"""Order 5: the E1046 target b = 5, c = 1088/91, d = 106282/4277 by lap words.

For scales A = 1..AMAX (A not a multiple of 5) and every primitive global-isolation start
(0, A, B, C, D distinct mod 5) with readings within distance DMAX of the target, and every global
instant R = A (u + 5 j) of the start with j = 0..JMAX: is the start's word feasible at the target?
A word feasible at both ends of the straight path is feasible along all of it (linear inequalities in
lam), so "yes" means a global isolation of that start survives to the target. Also lists the target's
own lonely words with R <= RMAX. Exact Fractions.
"""
from fractions import Fraction as F
import math
from order5_word_intervals_v1 import word_interval

T = [F(1), F(5), F(1088, 91), F(106282, 4277)]
AMAX, DMAX, JMAX, RMAX = 40, F(1, 2), 3, 30


def target_words():
    out = set()
    for x in T:
        k = 0
        while F(5 * k + 1) / x <= RMAX:
            R = F(5 * k + 1) / x
            m = tuple(math.floor(y * R / 5) for y in T)
            iv = word_interval(T, m)
            if iv is not None:
                out.add((iv, m))
            k += 1
    return sorted(out)


def main():
    tw = target_words()
    print(f"target lonely words with left end R <= {RMAX}: {len(tw)}")
    for (L, U), m in tw[:12]:
        print(f"  word {m}: R in [{L}, {U}] ~ [{float(L):.4f}, {float(U):.4f}]")
    hits = []
    tested = 0
    for A in range(1, AMAX + 1):
        if A % 5 == 0:
            continue
        rng = [range(max(A, math.floor((x - DMAX) * A)), math.ceil((x + DMAX) * A) + 1) for x in T[1:]]
        for B in rng[0]:
            for C in rng[1]:
                for D in rng[2]:
                    if not (B <= C <= D) or len({0, A % 5, B % 5, C % 5, D % 5}) != 5:
                        continue
                    if math.gcd(math.gcd(A, B), math.gcd(C, D)) != 1:
                        continue
                    xs0 = [F(1), F(B, A), F(C, A), F(D, A)]
                    tested += 1
                    for u in (1, 2, 3, 4):
                        for j in range(JMAX + 1):
                            Rg = F(A * (u + 5 * j))
                            m = [math.floor(x * Rg / 5) for x in xs0]
                            iv = word_interval(T, m)
                            if iv is not None:
                                hits.append((A, (B, C, D), u + 5 * j, tuple(m), iv))
    print(f"starts tested (A <= {AMAX}, readings within {DMAX}): {tested}; global words feasible at "
          f"target: {len(hits)}")
    for A, BCD, uu, m, (L, U) in hits[:20]:
        print(f"  A={A} start {BCD} instant R={A}*{uu}: word {m} feasible at target, R in "
              f"[{float(L):.4f}, {float(U):.4f}]")


if __name__ == "__main__":
    main()
