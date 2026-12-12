"""Order five, integer readings: an explicit witness for every depth profile. Exact.

Theorem (order five, integer readings). K_1..K_4 positive integers, not all divisible by 5; e = max of
the 5-adic valuations; D = 5^e, M = 5^(e+1). Some unit u mod M has K_i*u mod M in [D, 4D] for all i.

Construction (this file), with no counting argument:
  A reading of valuation e is clear at every unit (P1).
  The other readings ("low", at most three) have depth k = e - nu >= 1 and unit part Q = K / 5^nu.
  At the top scale a low reading is clear at u iff Q*u mod 5^(k+1) lies in [5^k, 4*5^k]: it depends
  only on u mod 5^(k+1).  Write [x]_m for the least nonnegative residue, inv for the inverse mod the
  reading's own modulus, S = {1,2,3}.
  n = 0 low readings : u = 1.
  n = 1               : u = [Q^-1 (5^k + 1)]_(5^(k+1)).
  n = 2, k1 > k2      : q = Q2*Q1^-1 mod 5^(k1+1); r = [q^-1 (5^k2 + 1)]_(5^(k2+1)); u = [Q1^-1 (5^k1 + r)].
                        (5^k alone is not a unit; the +1 keeps u coprime to 5.)
  n = 2, k1 = k2 = k  : q = Q2*Q1^-1 mod 5^(k+1), c = floor(q / 5^k), t the least element of S with
                        (t*(q mod 5) + c) mod 5 in S; u = [Q1^-1 (t*5^k + 1)].
  n = 3, k1 <= k2 <= k3 = j:
     k2 < j           : with i3 = Q3^-1 mod 5^(j+1): rho = the n = 2 witness of the normalised
                        readings (Q2*i3 mod 5^(k2+1), k2), (Q1*i3 mod 5^(k1+1), k1), a residue below
                        5^j; u = [i3 (5^j + rho)] mod 5^(j+1).
     k1 < k2 = j      : rho = the n = 1 witness of the normalised reading (Q1*i3 mod 5^(k1+1), k1);
                        q2 = Q2*i3 mod 5^(j+1);
                        E = floor(q2*rho / 5^j) mod 5; t the least element of S with
                        (t*(q2 mod 5) + E) mod 5 in S; u = [Q3^-1 (t*5^j + rho)].
     k1 = k2 = k3 = j : q = Q2*Q1^-1, q' = Q3*Q1^-1 mod 5^(j+1).  One of the twelve candidates
                        v = t*5^j + rho (t in S, rho in {1,2,3,4}) has v, q*v, q'*v in [5^j, 4*5^j]
                        (the finite lemma; its digit form is checked in Lean). u = [Q1^-1 v].
Part 1: every primitive multiset in 1..N (gcd 1).  Part 2: random vectors, top valuation <= 5.
Also recorded: whether the chosen witness is strict, its R = K_min*u/5^e against the slow window [1,4].
Usage: python3 order5_scale5_explicit_v1.py N [draws] [seed]
"""
import sys, random
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter

S = (1, 2, 3)


def nu5(K):
    s = 0
    while K % 5 == 0:
        K //= 5
        s += 1
    return s


def in_band(x, k):
    return 5 ** k <= x % 5 ** (k + 1) <= 4 * 5 ** k


def least_t(q0, off):
    for t in S:
        if (t * (q0 % 5) + off) % 5 in S:
            return t
    return None


def one(Q, k):
    return (pow(Q, -1, 5 ** (k + 1)) * (5 ** k + 1)) % 5 ** (k + 1)


def two(Q1, k1, Q2, k2):
    """Unit rho below 5^max(k1,k2)+1 clearing readings (Q1,k1) and (Q2,k2), k1 >= k2."""
    if k1 > k2:
        M1 = 5 ** (k1 + 1)
        q = (Q2 * pow(Q1, -1, M1)) % M1
        r = (pow(q, -1, 5 ** (k2 + 1)) * (5 ** k2 + 1)) % 5 ** (k2 + 1)
        return (pow(Q1, -1, M1) * (5 ** k1 + r)) % M1, 'two-diff'
    k = k1
    M = 5 ** (k + 1)
    q = (Q2 * pow(Q1, -1, M)) % M
    c = q // 5 ** k
    t = least_t(q, c)
    return (pow(Q1, -1, M) * (t * 5 ** k + 1)) % M, 'two-same'


def twelve(q, q2, j):
    M = 5 ** (j + 1)
    hits = [t * 5 ** j + rho for t in S for rho in (1, 2, 3, 4)
            if all(in_band(z * (t * 5 ** j + rho), j) for z in (1, q, q2))]
    return hits


def witness(Ks):
    nu = [nu5(K) for K in Ks]
    e = max(nu)
    low = [(Ks[i] // 5 ** nu[i], e - nu[i]) for i in range(4) if nu[i] < e]
    n = len(low)
    if n == 0:
        return 1, 'n0'
    if n == 1:
        Q, k = low[0]
        return one(Q, k), 'n1'
    if n == 2:
        low.sort(key=lambda p: -p[1])
        (Q1, k1), (Q2, k2) = low
        u, tag = two(Q1, k1, Q2, k2)
        return u, tag
    low.sort(key=lambda p: (p[1], p[0]))
    (Q1, k1), (Q2, k2), (Q3, j) = low
    MJ = 5 ** (j + 1)
    inv3 = pow(Q3, -1, MJ)
    if k2 < j:                                   # readings 1 and 2 both below depth j
        rho, _ = two((Q2 * inv3) % 5 ** (k2 + 1), k2, (Q1 * inv3) % 5 ** (k1 + 1), k1)
        assert rho < 5 ** j
        return (inv3 * (5 ** j + rho)) % MJ, 'n3-one-top'
    if k1 < j:                                   # readings 2 and 3 at depth j, reading 1 deeper
        rho = one((Q1 * inv3) % 5 ** (k1 + 1), k1)
        q2 = (Q2 * inv3) % MJ
        E = (q2 * rho // 5 ** j) % 5
        t = least_t(q2, E)
        if t is None:
            return None, 'NO t FOR TWO TOP READINGS'
        return (inv3 * (t * 5 ** j + rho)) % MJ, 'n3-two-top'
    q = (Q2 * pow(Q1, -1, MJ)) % MJ
    q2 = (Q3 * pow(Q1, -1, MJ)) % MJ
    hits = twelve(q, q2, j)
    if not hits:
        return None, 'NO CANDIDATE OF THE TWELVE'
    return (pow(Q1, -1, MJ) * hits[0]) % MJ, 'n3-twelve'


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    draws = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 20261212
    def check(Ks, ctr, exm):
        e = max(nu5(K) for K in Ks)
        D, M = 5 ** e, 5 ** (e + 1)
        u, tag = witness(Ks)
        ctr[tag] += 1
        if u is None or u % 5 == 0 or not all(D <= (K * u) % M <= 4 * D for K in Ks):
            ctr['VIOLATION'] += 1
            exm.setdefault('VIOLATION', (Ks, u, tag))
            return
        strict = all(D < (K * u) % M < 4 * D for K in Ks)
        ctr['strict' if strict else 'touch'] += 1
        Rw = min(Ks) * u / 5 ** e
        ctr['witness R in [1,4]' if Rw <= 4 else 'witness R beyond 4'] += 1
        if M <= 3125:                              # number of clear units, small moduli
            c0 = sum(1 for x in range(M) if x % 5 and all(D <= (K * x) % M <= 4 * D for K in Ks))
            ctr['clear units: %s' % ('1' if c0 == 1 else '2' if c0 == 2 else '3+')] += 1
            if c0 <= 2:
                exm.setdefault('few clear units', (Ks, c0))

    c = Counter()
    ex = {}
    tot = 0
    for Ks in combinations_with_replacement(range(1, N + 1), 4):
        if reduce(gcd, Ks) != 1:
            continue
        tot += 1
        check(Ks, c, ex)
    print(f"Part 1: N={N}: primitive multisets {tot}")
    for k2 in sorted(c):
        print(f"  {k2}: {c[k2]}")
    print("  examples:", ex)
    c2 = Counter(); ex2 = {}
    rng = random.Random(seed)
    used = 0
    while used < draws:
        vs = [rng.randint(0, 6) for _ in range(4)]
        Ks = sorted(5 ** v * rng.randint(1, 400) for v in vs)
        if max(nu5(K) for K in Ks) > 5:
            continue
        used += 1
        g = reduce(gcd, Ks)
        check(tuple(K // g for K in Ks), c2, ex2)
    print(f"Part 2: {draws} random vectors (valuations 0..6, parts 1..400, top valuation <= 5, seed {seed})")
    for k2 in sorted(c2):
        print(f"  {k2}: {c2[k2]}")
    print("  examples:", ex2)


if __name__ == '__main__':
    main()
