"""Order n (checked at n = 5): every lonely word of an arrangement is a displaced phi(n) global word.

Construction [P]: arrangement T (positive distinct speeds), subject s, lonely word m for s at T
(m_j = floor(d_j t) at a lonely t, d_j = |v_j - v_s|). Build an integer arrangement G with the same
speed order: subject speed S0, others S0 + sigma_j D_j (sigma_j = sign of v_j - v_s), with
D_j = n m_j + r_j, r_j in {1..n-1}, chosen so that sigma_j r_j are distinct nonzero residues mod n and
the D_j increase with d_j on each side. Then G's speeds are distinct mod n (a phi(n) global isolation
at t = u/n), and at t = 1/n the subject's word at G is floor(D_j / n) = m_j. Word feasibility is a set of
linear inequalities in the readings (cone), so m is lonely along the whole straight path G -> T.

Check here: for every subject of the given arrangements and its first lonely word (cascade landing),
build G and verify exactly: residues distinct mod n; same speed order; all speeds positive; the word
of G at t = 1/n is m; m is feasible at lam = 0, 1/2, 1 of the straight speed path. Exact Fractions.
"""
from fractions import Fraction as F
import math, itertools
from order5_cluster_chain_v1 import cascade
from order5_displacement_paths_v1 import pick

N = 5


def first_word(ds):
    """Subject's first lonely word from the cascade, in units of d_min (R = N d_min t)."""
    dm = min(ds)
    xs = [d / dm for d in ds]
    named = [(str(i), x) for i, x in enumerate(xs)]
    R, _ = cascade(named)
    t = R / (N * dm)
    return [math.floor(d * t) for d in ds], t


def feasible(ds, m):
    L = max(F(N * mi + 1) / (N * d) for d, mi in zip(ds, m))
    U = min(F(N * mi + N - 1) / (N * d) for d, mi in zip(ds, m))
    return L <= U


def build_grid(V, s, m):
    others = [j for j in range(len(V)) if j != s]
    sig = {j: (1 if V[j] > V[s] else -1) for j in others}
    d = {j: abs(V[j] - V[s]) for j in others}
    # group by (side, block m_j); assign target residues rho (a permutation of 1..N-1) so that
    # within each group the r = sigma * rho mod N increase with d.
    for perm in itertools.permutations(range(1, N)):
        rho = dict(zip(others, perm))
        r = {j: (sig[j] * rho[j]) % N for j in others}
        D = {j: N * m[others.index(j)] + r[j] for j in others}
        ok = True
        for i in others:
            for j in others:
                if sig[i] == sig[j] and d[i] < d[j] and not D[i] < D[j]:
                    ok = False
        if ok:
            S0 = max(D.values()) + 1
            G = [None] * len(V)
            G[s] = F(S0)
            for j in others:
                G[j] = F(S0 + sig[j] * D[j])
            return G
    return None


def check(V, s):
    ds = [abs(V[j] - V[s]) for j in range(len(V)) if j != s]
    m, t = first_word(ds)
    assert feasible(ds, m)
    G = build_grid(V, s, m)
    if G is None:
        return "no grid"
    res_ok = len({int(g) % N for g in G}) == N
    order_ok = all((V[i] < V[j]) == (G[i] < G[j]) for i in range(len(V)) for j in range(len(V)) if i != j)
    pos_ok = all(g > 0 for g in G)
    gd = [abs(G[j] - G[s]) for j in range(len(V)) if j != s]
    word_ok = [math.floor(x * F(1, N)) for x in gd] == m and feasible(gd, m)
    path_ok = True
    for lam in (F(0), F(1, 2), F(1)):
        W = [(1 - lam) * G[i] + lam * V[i] for i in range(len(V))]
        path_ok &= feasible([abs(W[j] - W[s]) for j in range(len(V)) if j != s], m)
    return (res_ok, order_ok, pos_ok, word_ok, path_ok)


def main():
    import collections
    tally = collections.Counter()
    # the 334 targets as end-subject arrangements: subject speed 1, others 1 + readings
    for w, t, R, word in pick(8, 8):
        V = [F(1), F(2), 1 + t[0], 1 + t[1], 1 + t[2]]
        if len(set(V)) < 5:
            tally["skipped (equal speeds)"] += 1
            continue
        for s in range(5):
            tally[check(V, s)] += 1
    for V in ([F(1), F(2), F(3), F(6), F(11)],
              [F(11, 10), F(49, 10), F(47, 5), F(97, 10), F(57, 5)],
              [F(1), F(2), F(6), F(1179, 91), F(110559, 4277)]):
        for s in range(5):
            tally[check(V, s)] += 1
    print("(residues distinct mod 5, same speed order, positive, grid word = m at t=1/5, "
          "m feasible on the path at lam 0, 1/2, 1): count")
    for k, v in sorted(tally.items(), key=str):
        print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
