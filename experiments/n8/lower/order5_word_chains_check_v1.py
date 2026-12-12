"""Order 5: exact check of the two relay examples in the external note
'General lap-word geometry and multi-stage relays' (owner-supplied, 2026-12-12).

Readings d_j(lam) affine in lam. Word m feasible with a clear time t <= 1 iff, for all i, j,
(5 m_i + 1) d_j <= (5 m_j + 4) d_i, and (5 m_i + 1) / (5 d_i) <= 1 for all i. Each is a linear
inequality in lam; the feasible lam-set in [0, 1] is computed exactly as an interval.
"""
from fractions import Fraction as F


def lin_interval(constraints):
    """constraints: list of (a, b) meaning a + b*lam >= 0. Returns [lo, hi] within [0, 1] or None."""
    lo, hi = F(0), F(1)
    for a, b in constraints:
        if b == 0:
            if a < 0:
                return None
        elif b > 0:
            lo = max(lo, -a / b)
        else:
            hi = min(hi, -a / b)
    return (lo, hi) if lo <= hi else None


def feasible(ds, m):
    """ds: list of (p, q) with d = p + q lam."""
    cons = []
    for i, (pi, qi) in enumerate(ds):
        for j, (pj, qj) in enumerate(ds):
            # (5 m_j + 4) d_i - (5 m_i + 1) d_j >= 0
            A, B = 5 * m[j] + 4, 5 * m[i] + 1
            cons.append((A * pi - B * pj, A * qi - B * qj))
        # 5 d_i - (5 m_i + 1) >= 0
        cons.append((5 * pi - (5 * m[i] + 1), 5 * qi))
    return lin_interval(cons)


def main():
    print("Example 1: subject 4 on (1,2,3,6,11) -> (1,3,4,5,12); readings (5-lam, 4-2lam, 3-2lam, 5+2lam)")
    ds = [(F(5), F(-1)), (F(4), F(-2)), (F(3), F(-2)), (F(5), F(2))]
    for m in [(0, 0, 0, 0), (1, 0, 0, 1), (0, 0, 0, 1)]:
        print(f"  word {m}: lam-interval {feasible(ds, m)}")
    print("Example 2: subject 3 on V=(11/10,49/10,47/5,97/10,57/5) -> G=(1,5,8,9,12)")
    V = [F(11, 10), F(49, 10), F(47, 5), F(97, 10), F(57, 5)]
    G = [F(1), F(5), F(8), F(9), F(12)]
    s = 2
    ds = []
    for j in range(5):
        if j == s:
            continue
        p = abs(V[j] - V[s])
        sign = 1 if V[j] > V[s] else -1
        assert (G[j] > G[s]) == (V[j] > V[s])
        q = sign * ((G[j] - G[s]) - (V[j] - V[s]))
        ds.append((p, q))
    print(f"  readings at lam=0: {[str(p) for p, q in ds]}, at lam=1: {[str(p + q) for p, q in ds]}")
    for m in [(6, 3, 0, 1), (4, 2, 0, 1), (3, 1, 0, 1), (5, 2, 0, 3)]:
        print(f"  word {m}: lam-interval {feasible(ds, m)}")


if __name__ == "__main__":
    main()
