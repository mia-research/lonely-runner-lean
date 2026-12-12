"""Order 5: detail of the 8 targets of order5_relay_cover_v1 that need a relay (scale A = 1): the
global word, where it dies (lam, its single lonely R there, which readings sit on the edges), the
relay word, its lam-interval and its lonely R-interval at the death point. Also, over all 334 targets
and A = 1..4, the number of paths with a gap and the largest number of words used. Exact Fractions.
"""
from fractions import Fraction as F
import math, collections
from order5_displacement_paths_v1 import pick
from order5_global_starts_v1 import nearest_global
from order5_relay_cover_v1 import lam_interval, words_at, relay

N = 5


def R_interval(xs, m):
    L = max(F(5 * mi + 1) / x for x, mi in zip(xs, m))
    U = min(F(5 * mi + 4) / x for x, mi in zip(xs, m))
    return L, U


def main():
    gaps, kmax = collections.Counter(), 0
    for w, t, Rstar, word in pick(8, 8):
        t = list(t)
        for A in range(1, 5):
            dist, P0 = nearest_global(t, A)
            ok, k, r = relay(P0, t, A)
            gaps[(A, ok)] += 1
            kmax = max(kmax, k)
            if A == 1 and ok and k > 1:
                HI = F(4)
                xs0 = [F(1)] + P0
                g = [tuple(math.floor(x * u / N) for x in xs0) for u in (1, 2, 3, 4)]
                ivs = [(m, lam_interval(P0, t, m, HI)) for m in g]
                m0, iv0 = max(((m, iv) for m, iv in ivs if iv and iv[0] == 0), key=lambda z: z[1][1])
                lam = iv0[1]
                xs = [F(1)] + [(1 - lam) * p + lam * q for p, q in zip(P0, t)]
                L, U = R_interval(xs, m0)
                cand = [(m, lam_interval(P0, t, m, HI)) for m in words_at(xs, HI)]
                cand = [(m, iv) for m, iv in cand if iv and iv[0] <= lam and iv[1] > lam]
                m1, iv1 = max(cand, key=lambda z: z[1][1])
                L1, U1 = R_interval(xs, m1)
                print(f"{w:8s} start {[str(x) for x in P0]} target {[str(x) for x in t]}")
                print(f"   global word {m0} on lam {[str(z) for z in iv0]}; at lam={lam} its lonely R = "
                      f"[{L}, {U}] ~{float(L):.5f}")
                print(f"   relay word {m1} on lam {[str(z) for z in iv1]}; at the death point its R = "
                      f"[{float(L1):.5f}, {float(U1):.5f}]")
    print("paths (A, reached):", dict(sorted(gaps.items())), "largest number of words:", kmax)


if __name__ == "__main__":
    main()
