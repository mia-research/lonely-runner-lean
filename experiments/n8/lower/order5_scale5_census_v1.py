"""Order five, integer readings: the phi(5) classes read at the top 5-adic scale. Exact census.

One subject of order five has four readings. Take positive integers K with not all divisible by 5
(here: primitive multisets, gcd 1, entries in 1..N). Let nu(K) be the 5-adic valuation and e the
largest valuation among the four readings. At scale D = 5^e, M = 5^(e+1), the instants u/M with
gcd(u, 5) = 1 are the four classes u0/5 (u0 in {1,2,3,4}) read across D laps (u = u0 + 5*l).
Reading K is clear at u/M iff K*u mod M lies in the band [D, 4D] (distance >= 1/5 from the integers).

Depth of a reading: d = e - nu(K). Three statements are checked exactly on every reading of every
vector of the census (counts 'violations'):
  P1  d = 0           : clear at every unit u.
  P2  d >= 1          : blocked at exactly 8*5^(e-1) of the 4*5^e units (independent of d).
                        (v1 first stated (2*5^d - 2)*5^(e-d): it forgot to remove the multiples of 5
                        from the two blocks outside the band; corrected the same day.)
  P3  d >= 1          : never exactly on an edge of the band (K*u mod M is never D or 4D).
Profile: the four depths sorted, largest first. n_low = number of readings of depth >= 1.
  n_low <= 2: the union bound leaves at least 4*5^(e-1) clear units (e >= 1).
  n_low = 3  : the residual class (exactly one reading at the top valuation); counted by profile,
               with the number of top-scale clear units and whether one is strict.
Strict: no reading on an edge at that unit (an interior lonely instant, so isolation survives every
small change of the readings).
Usage: python3 order5_scale5_census_v1.py N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter


def nu5(K):
    s = 0
    while K % 5 == 0:
        K //= 5
        s += 1
    return s


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    units_cache, blocked_cache = {}, {}

    def units(e):
        if e not in units_cache:
            M = 5 ** (e + 1)
            units_cache[e] = frozenset(u for u in range(M) if u % 5)
        return units_cache[e]

    def blocked(K, e):
        key = (K, e)
        if key not in blocked_cache:
            M, D = 5 ** (e + 1), 5 ** e
            blocked_cache[key] = frozenset(u for u in units(e) if not (D <= (K * u) % M <= 4 * D))
        return blocked_cache[key]

    tot = 0
    viol = Counter()
    by_nlow = Counter()
    clear_hist = Counter()          # (profile, c0) for n_low = 3
    strict_hist = Counter()
    ub_floor_ok = True
    examples = {}

    for Ks in combinations_with_replacement(range(1, N + 1), 4):
        if reduce(gcd, Ks) != 1:
            continue
        tot += 1
        nu = [nu5(K) for K in Ks]
        e = max(nu)
        M, D = 5 ** (e + 1), 5 ** e
        depths = [e - v for v in nu]
        U = units(e)
        covered = set()
        for K, d in zip(Ks, depths):
            B = blocked(K, e)
            if d == 0:
                if B:
                    viol['P1'] += 1
            else:
                if len(B) != 8 * 5 ** (e - 1):
                    viol['P2'] += 1
                if any((K * u) % M in (D, 4 * D) for u in U):
                    viol['P3'] += 1
            covered |= B
        clear = U - covered
        c0 = len(clear)
        n_low = sum(1 for d in depths if d >= 1)
        profile = tuple(sorted(depths, reverse=True))
        by_nlow[n_low] += 1
        if n_low <= 2:
            floor = 4 * 5 ** (e - 1)
            if c0 < floor or c0 <= 0:
                ub_floor_ok = False
                print("UNION-BOUND FLOOR VIOLATED", Ks, c0, floor)
        else:
            clear_hist[(profile, min(c0, 5))] += 1
            strict = any(all((K * u) % M not in (D, 4 * D) for K in Ks) for u in clear)
            strict_hist[(profile, c0 > 0, strict)] += 1
            if c0 not in examples:
                examples[c0] = (Ks, e, depths)

    print(f"N={N}: primitive multisets of 4 readings: {tot}")
    print("violations of P1 (top valuation clear at every unit), P2 (blocked count), P3 (no edge):", dict(viol))
    print("union-bound floor met on every vector with at most two low readings:", ub_floor_ok)
    print("by number of readings below the top valuation:", dict(sorted(by_nlow.items())))
    print("residual class (three low readings), by profile: total / top-scale clear / strict")
    prof_tot, prof_clear, prof_strict = Counter(), Counter(), Counter()
    for (prof, c), n in clear_hist.items():
        prof_tot[prof] += n
        if c > 0:
            prof_clear[prof] += n
    for (prof, has, st), n in strict_hist.items():
        if has and st:
            prof_strict[prof] += n
    for prof in sorted(prof_tot):
        print(f"  {prof}: {prof_tot[prof]} / {prof_clear[prof]} / {prof_strict[prof]}")
    print("residual class: number of clear units at the top scale (5 = '5 or more'):")
    for (prof, c), n in sorted(clear_hist.items()):
        print(f"  {prof} c0={c}: {n}")
    print("first example per clear-unit count:", examples)


if __name__ == '__main__':
    main()
