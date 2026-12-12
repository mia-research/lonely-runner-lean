"""Order 5: exact checks of two external notes (owner-supplied, 2026-12-12):
'All-residue-grid neighbourhood and all-touch audit' and 'Terminal walls and resonant no-gap relays'.

1. Wall X = (24/5, 2, 6/5, 16/5) (subject 3 on (1,4,6,7,9) -> (1,3,5,7,9) at lam = 1/5): lonely
   components with t <= 1 (claimed all singletons: 1/6, 1/4, 3/8), and the later interval
   [11/10, 19/16]; word lam-ranges [1/5,1], [0,1/5], [1/5,1].
2. Path (1,2,3,6,7) -> (1,2,4,5,8), subject 1 (speeds move proportionally): word (0,1,2,3) claimed
   feasible on lam in [1/10, 29/30] with lonely t-interval [1/2, 19/33] at lam = 3/5.
Lonely: every d_j t has fractional part in [1/5, 4/5]. Exact Fractions.
"""
from fractions import Fraction as F
import math


def lonely_components(ds, T):
    """Components of {t in (0, T]: all d t clear}. Returns list of (L, U)."""
    iv = []
    for d in ds:
        for k in range(0, math.ceil(T * d) + 2):
            iv.append((F(5 * k - 1, 5) / d, F(5 * k + 1, 5) / d))
    iv.sort()
    out, cur = [], F(0)
    for l, r in iv:
        if r <= cur:
            continue
        if l >= cur and cur > 0:
            out.append((cur, min(l, T)))
        cur = max(cur, r)
        if cur > T:
            break
    if cur <= T:
        out.append((cur, T))
    return [(a, b) for a, b in out if a <= b and a <= T]


def word_lam(dsfun, m, lo=F(0), hi=F(1)):
    """lam-interval where word m is feasible; ds(lam) affine given as list of (p, q)."""
    for i, (pi, qi) in enumerate(dsfun):
        for j, (pj, qj) in enumerate(dsfun):
            A, B = 5 * m[j] + 4, 5 * m[i] + 1
            a, b = A * pi - B * pj, A * qi - B * qj
            if b == 0:
                if a < 0:
                    return None
            elif b > 0:
                lo = max(lo, -a / b)
            else:
                hi = min(hi, -a / b)
    return (lo, hi) if lo <= hi else None


def pinners(ds, t):
    L = [j for j, d in enumerate(ds) if (d * t) % 1 == F(1, 5)]
    U = [j for j, d in enumerate(ds) if (d * t) % 1 == F(4, 5)]
    return L, U


def main():
    X = [F(24, 5), F(2), F(6, 5), F(16, 5)]
    print("1. wall readings", [str(x) for x in X])
    for a, b in lonely_components(X, F(2)):
        m = tuple(math.floor(d * a) for d in X)
        print(f"   component [{a}, {b}] word {m} pinners at left end {pinners(X, a)}")
    path = [(F(5), F(-1)), (F(2), F(0)), (F(1), F(1)), (F(3), F(1))]  # readings at lam
    for m in [(0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 1)]:
        print(f"   word {m} lam-range {word_lam(path, m)}")
    print("2. path (1,2,3,6,7) -> (1,2,4,5,8), subject 1")
    V, G = [1, 2, 3, 6, 7], [1, 2, 4, 5, 8]
    ds = [(F(V[j] - V[0]), F((G[j] - G[0]) - (V[j] - V[0]))) for j in range(1, 5)]
    print("   word (0,1,2,3) lam-range", word_lam(ds, (0, 1, 2, 3)))
    lam = F(3, 5)
    X2 = [p + q * lam for p, q in ds]
    m = (0, 1, 2, 3)
    L = max(F(5 * mi + 1, 5) / d for d, mi in zip(X2, m))
    U = min(F(5 * mi + 4, 5) / d for d, mi in zip(X2, m))
    print(f"   at lam=3/5 readings {[str(x) for x in X2]}: word interval [{L}, {U}]")


if __name__ == "__main__":
    main()
