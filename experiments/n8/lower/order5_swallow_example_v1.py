"""Order 5: the external note's example for 'one swallowed component per fast zone', checked exactly.

Speeds (1, 2, 59, 61, 119), subject speed 1: readings 1, 58, 60, 118 (d_min = 1). Gate I_0 = [1, 4]
in R = 5 t. K_0 = points of [1, 4] where readings 1, 58, 60 are clear. For each component W = [L, U]
of K_0: d = 118 clear at L (exposed at L), or its active zone's exit E <= U (exposed at E), or E > U
(swallowed, with the d-lap of the zone). Also the cascade word length and landing.
Exact Fractions.
"""
from fractions import Fraction as F
import math
from order5_word_map_v1 import in_way, first_lonely_R
from order5_cluster_chain_v1 import cascade

N = 5


def clear(x, R):
    return not in_way(x, R)[0]


def comps(xs, lo, hi):
    iv = sorted(((F(N * k - 1) / x, F(N * k + 1) / x) for x in xs
                 for k in range(0, math.ceil(hi * x / N) + 2)), key=lambda z: z[0])
    out, cur = [], lo
    for l, r in iv:
        if r <= cur:
            continue
        if l >= cur:
            if l > hi:
                break
            out.append((cur, l))
        cur = max(cur, r)
        if cur > hi:
            break
    if cur <= hi:
        out.append((cur, hi))
    return out


def main():
    xs = [F(1), F(58), F(60)]
    d = F(118)
    seen = []
    for L, U in comps(xs, F(1), F(4)):
        if clear(d, L):
            print(f"W=[{L},{U}]: d clear at L -> exposed at R={L}")
            break
        w, j = in_way(d, L)
        E = F(N * j + 1) / d
        if E <= U:
            print(f"W=[{L},{U}]: d's lap-{j} zone exits at {E} <= U -> exposed at R={E}")
            break
        print(f"W=[{L},{U}] ~[{float(L):.5f},{float(U):.5f}]: swallowed by d's lap-{j} zone")
        seen.append(j)
    print(f"swallowed components: {len(seen)}, d-laps {seen}; laps strictly increasing: "
          f"{all(a < b for a, b in zip(seen, seen[1:]))}")
    R, word = cascade([("a", F(1)), ("b", F(58)), ("c", F(60)), ("d", d)])
    print(f"cascade: {len(word)} moves, landing R*={R}; first lonely (brute force): "
          f"{first_lonely_R([F(1), F(58), F(60), d], R) == R}")


if __name__ == "__main__":
    main()
