"""Order 5: the paths of order5_relay_detail_v1 (A = 1) where the global word ends at the time bound
R = 4 rather than at a facet. Raise the bound to HI = 8 and 20 and recompute that word's lam-interval
(same word, same path): does it then reach the target? Exact Fractions.
"""
from fractions import Fraction as F
import math
from order5_displacement_paths_v1 import pick
from order5_global_starts_v1 import nearest_global
from order5_relay_cover_v1 import lam_interval

N = 5
for w, t, Rstar, word in pick(8, 8):
    t = list(t)
    dist, P0 = nearest_global(t, 1)
    xs0 = [F(1)] + P0
    g = [tuple(math.floor(x * u / N) for x in xs0) for u in (1, 2, 3, 4)]
    ivs = [(m, lam_interval(P0, t, m, F(4))) for m in g]
    ivs = [(m, iv) for m, iv in ivs if iv and iv[0] == 0]
    m0, iv0 = max(ivs, key=lambda z: z[1][1])
    if iv0[1] == 1:
        continue
    lam = iv0[1]
    xs = [F(1)] + [(1 - lam) * p + lam * q for p, q in zip(P0, t)]
    L = max(F(5 * mi + 1) / x for x, mi in zip(xs, m0))
    if L != 4:
        continue
    print(f"{w} start {[str(x) for x in P0]} target {[str(x) for x in t]} word {m0}: "
          f"HI=4 lam {[str(z) for z in iv0]}; HI=8 {[str(z) for z in lam_interval(P0, t, m0, F(8))]}; "
          f"HI=20 {[str(z) for z in lam_interval(P0, t, m0, F(20))]}")
