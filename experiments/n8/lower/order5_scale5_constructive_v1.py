"""Order five, integer readings: the proof of the top-scale class theorem followed branch by branch.

Theorem (order five, integer readings). Let K_1..K_4 be positive integers, not all divisible by 5.
Let e be the largest 5-adic valuation among them, D = 5^e, M = 5^(e+1). Then some unit u mod M has
K_i*u mod M in [D, 4D] for all i: at t = u/M every reading is at distance >= 1/5 from the integers.

This script runs the proof's own construction on every vector and checks each of its claims exactly:
  P1  a reading of valuation e is clear at every unit u.
  P2  (e >= 1) a reading of valuation < e is blocked at exactly 8*5^(e-1) of the 4*5^e units.
  P3  a reading of valuation < e is never exactly on an edge D or 4D at a unit u.
  n_low = number of readings below the top valuation.
  UB    n_low <= 2: at least 4*5^(e-1) clear units (e >= 1; all 4*5^e when e = 0).
  RES   n_low = 3: depths k_i = e - nu_i >= 1, j = max k_i, unit parts Q_i. Among units mod 5^(j+1):
        one top-depth reading : every unit clear for the other two has 3 good lifts s in Z/5
        two top-depth readings: every unit clear for the other one has a good lift (two 3-sets of Z/5 meet)
        three top-depth readings: one of the 12 candidates t*5^j + rho (t in {1,2,3}, rho in {1..4})
                                clears all three, after dividing by the inverse of one unit part.
        A lift is u' = u + s*5^j with s in Z/5 (readings of smaller depth do not change).
Part 1: every primitive multiset in 1..N.  Part 2: random vectors with 5-adic structure (top valuation <= 5).
Part 3 (N3 <= N): the cascade's landing against the class witnesses.
Usage: python3 order5_scale5_constructive_v1.py N [N3] [draws] [seed]
"""
import sys, random
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from fractions import Fraction as F
from collections import Counter

N5 = 5


def nu5(K):
    s = 0
    while K % 5 == 0:
        K //= 5
        s += 1
    return s


class Checker:
    def __init__(self):
        self.c = Counter()
        self.examples = {}
        self.mins = {}
        self.cache = {}

    def blocked(self, K, e):
        key = (K, e)
        if key not in self.cache:
            D, M = 5 ** e, 5 ** (e + 1)
            self.cache[key] = frozenset(u for u in range(M) if u % 5 and not (D <= (K * u) % M <= 4 * D))
        return self.cache[key]

    def units(self, e):
        key = ('u', e)
        if key not in self.cache:
            self.cache[key] = frozenset(u for u in range(5 ** (e + 1)) if u % 5)
        return self.cache[key]

    def note(self, key, val=None):
        self.c[key] += 1
        if val is not None and key not in self.examples:
            self.examples[key] = val

    def construct(self, Ks):
        """Follow the proof; return (branch, u) with u a unit mod 5^(j+1) <= 5^(e+1)."""
        nu = [nu5(K) for K in Ks]
        e = max(nu)
        D, M = 5 ** e, 5 ** (e + 1)
        units = self.units(e)
        # P1-P3 on every reading
        for K, v in zip(Ks, nu):
            bl = self.blocked(K, e)
            if v == e:
                if bl:
                    self.note('VIOLATION P1', (Ks, K))
            else:
                if e >= 1 and len(bl) != 8 * 5 ** (e - 1):
                    self.note('VIOLATION P2', (Ks, K, len(bl)))
                if any((K * u) % M in (D, 4 * D) for u in units):
                    self.note('VIOLATION P3', (Ks, K))
        covered = set()
        for K in Ks:
            covered |= self.blocked(K, e)
        clear = sorted(units - covered)
        low = [i for i in range(4) if nu[i] < e]
        if len(clear) == 0:
            self.note('VIOLATION no clear unit', Ks)
        self.note('n_low=%d' % len(low))
        if len(low) <= 2:
            floor = 4 * 5 ** e if e == 0 else 4 * 5 ** (e - 1)
            if e >= 1 and len(clear) < floor:
                self.note('VIOLATION UB floor', (Ks, len(clear), floor))
            self.note('UB clear>=floor %s' % (len(clear) >= floor))
            return ('UB%d' % len(low), clear[0] if clear else None, e)
        Q = {i: Ks[i] // 5 ** nu[i] for i in low}
        k = {i: e - nu[i] for i in low}
        j = max(k.values())
        MJ = 5 ** (j + 1)

        def clr(i, u):
            d = 5 ** k[i]
            return d <= (Q[i] * u) % 5 ** (k[i] + 1) <= 4 * d

        top = [i for i in low if k[i] == j]
        others = [i for i in low if k[i] < j]
        if len(top) <= 2:
            ok = [u for u in range(MJ) if u % 5 and all(clr(i, u) for i in others)]
            self.mins.setdefault('RES%d |ok|' % len(top), []).append(len(ok))
            for u in ok:
                good = [s for s in range(5)          # s is a free digit of Z/5 here (no identity reading)
                        if all(5 ** j <= (Q[i] * (u + s * 5 ** j)) % MJ <= 4 * 5 ** j for i in top)]
                self.mins.setdefault('RES%d good lifts (of 5)' % len(top), []).append(len(good))
                if good:
                    return ('RES%d' % len(top), u + good[0] * 5 ** j, e)
                self.note('RES%d lift with no good s' % len(top), (Ks, u))
            self.note('VIOLATION RES no unit for the other readings', Ks)
            return ('FAIL', None, e)
        # three readings at depth j
        a, b, c2 = top
        inv = pow(Q[a], -1, MJ)
        q, q2 = (Q[b] * inv) % MJ, (Q[c2] * inv) % MJ
        sols = []
        for t in (1, 2, 3):
            for rho in (1, 2, 3, 4):
                v = t * 5 ** j + rho
                if all(5 ** j <= (z * v) % MJ <= 4 * 5 ** j for z in (1, q, q2)):
                    sols.append(v)
        self.mins.setdefault('RES3 candidates (of 12)', []).append(len(sols))
        if not sols:
            self.note('VIOLATION RES3 no candidate', (Ks, q, q2, j))
            return ('FAIL', None, e)
        return ('RES3', (inv * sols[0]) % MJ, e)

    def run(self, Ks, landing=False):
        branch, u, e = self.construct(Ks)
        self.note('branch ' + branch[:4])
        if u is None:
            return
        D, M = 5 ** e, 5 ** (e + 1)
        if u % 5 == 0 or u >= M or not all(D <= (K * u) % M <= 4 * D for K in Ks):
            self.note('VIOLATION constructed u is not a clear unit', (Ks, u))
        if landing:
            self.landing(Ks, u, e)

    def landing(self, Ks, u, e):
        Kmin = min(Ks)
        Rw = F(Kmin * u, 5 ** e)                  # R of the constructed class witness
        xs = [F(K, Kmin) for K in Ks if K != Kmin] if Ks.count(Kmin) == 1 else [F(K, Kmin) for K in Ks[1:]]
        # cascade from R = 1 in units of the least reading
        R = F(1)
        while True:
            best = None
            for x in set(xs):
                y = R * x
                kk = (2 * y + 5) // 10           # round(y/5)
                if abs(y - 5 * kk) < 1:
                    ex = F(5 * kk + 1) / x
                    if best is None or ex > best:
                        best = ex
            if best is None:
                break
            R = best
        self.note('landing <= constructed witness' if R <= Rw else 'VIOLATION landing > witness', (Ks, R, Rw))
        self.note('constructed witness in slow window [1,4]' if Rw <= 4 else 'constructed witness beyond R=4')
        self.note('landing in slow window' if R < 4 else 'VIOLATION landing beyond R=4', (Ks, R))
        self.note('landing equals a class witness' if (R * 5 ** e).denominator == 1 and (R * 5 ** e).numerator % 5 else
                  'landing not a top-scale class instant')


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    N3 = int(sys.argv[2]) if len(sys.argv) > 2 else min(N, 24)
    draws = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 20261212
    ck = Checker()
    tot = 0
    for Ks in combinations_with_replacement(range(1, N + 1), 4):
        if reduce(gcd, Ks) != 1:
            continue
        tot += 1
        ck.run(Ks, landing=(max(Ks) <= N3))
    print(f"Part 1: N={N}, primitive multisets {tot}; landing compared where max reading <= {N3}")
    for k2 in sorted(ck.c):
        print(f"  {k2}: {ck.c[k2]}")
    for k2, v in sorted(ck.mins.items()):
        print(f"  min over vectors of {k2}: {min(v)}")
    print("  examples:", ck.examples)
    ck2 = Checker()
    rng = random.Random(seed)
    for _ in range(draws):
        vs = [rng.randint(0, 6) for _ in range(4)]
        Ks = sorted(5 ** v * rng.randint(1, 400) for v in vs)   # the part coprime to 5 may add valuation
        if max(nu5(K) for K in Ks) > 5:
            ck2.note('draw skipped: top valuation above 5')
            continue
        g = reduce(gcd, Ks)
        ck2.run(tuple(K // g for K in Ks))
    print(f"Part 2: {draws} random vectors (valuations 0..6, parts 1..400, top valuation <= 5, seed {seed}), reduced by gcd")
    for k2 in sorted(ck2.c):
        print(f"  {k2}: {ck2.c[k2]}")
    for k2, v in sorted(ck2.mins.items()):
        print(f"  min over vectors of {k2}: {min(v)}")
    print("  examples:", ck2.examples)


if __name__ == '__main__':
    main()
