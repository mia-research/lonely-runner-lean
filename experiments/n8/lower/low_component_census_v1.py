"""Census of seven-reading integer vectors outside four_high/layered (E1053-E1054): at the top scale
k = v - 2 some consecutive-valuation component of readings below k has four or more readings.
Exact integer arithmetic. Primitive multisets (gcd 1) of 7 readings in 1..N. Threshold 1/8.
Usage: python3 low_component_census_v1.py N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter

N = int(sys.argv[1]) if (len(sys.argv) > 1 and __name__ == '__main__') else 20

def nu2(K):
    s = 0
    while K % 2 == 0:
        K //= 2; s += 1
    return s

def clear_frac(K, a, b):          # reading K clear at a/b
    x = (K * a) % b
    return b <= 8 * x <= 7 * b

def cascade(Ks):
    P = min(Ks); a, b = 1, 8 * P; ch = 0
    while True:
        best = None
        for K in Ks:
            if not clear_frac(K, a, b):
                m, x = divmod(K * a, b)
                if 8 * x < b: na, nb = 8 * m + 1, 8 * K
                else: na, nb = 8 * (m + 1) + 1, 8 * K
                if best is None or na * best[1] > best[0] * nb:
                    best = (na, nb, K)
        if best is None:
            return a, b, ch
        a, b = best[0], best[1]; ch += 1
        if a >= b:
            return None

def top_witness(Ks, k):
    D = 2 ** k; M = 8 * D
    for u in range(1, M, 2):
        if all(D <= (u * K) % M <= 7 * D for K in Ks):
            return u
    return None

def components(lv):
    lv = sorted(lv); comps = []; cur = [lv[0]]
    for x in lv[1:]:
        if x - cur[-1] <= 1: cur.append(x)
        else: comps.append(cur); cur = [x]
    comps.append(cur)
    return comps

def main():
    tot = 0; resid = 0
    shape = Counter(); witness = Counter(); chains = Counter(); land_val = Counter()
    examples = {}
    for Ks in combinations_with_replacement(range(1, N + 1), 7):
        if reduce(gcd, Ks) != 1: continue
        tot += 1
        vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
        low = [x for x in vs if x < k]
        if not low: continue
        comps = components(low)
        big = [c for c in comps if len(c) >= 4]
        if not big: continue
        resid += 1
        sig = tuple(len(c) for c in comps)
        w = top_witness(Ks, k)
        shape[(k, sig)] += 1
        witness[w is not None] += 1
        if w is None:
            res = cascade(Ks)
            if res is None:
                print("NO LANDING", Ks); continue
            a, b, ch = res
            chains[ch] += 1
            P = b // 8
            land_val[(nu2(P) < k, nu2(P) - k)] += 1
            key = ('cov', ch)
            if key not in examples: examples[key] = (Ks, f"{a}/{b}")
    print(f"N={N}: primitive multisets {tot}; outside both theorems {resid}")
    print("by (k, component sizes):", dict(sorted(shape.items())))
    print("top-scale witness exists:", dict(witness))
    print("no top witness: cascade changes from bound:", dict(sorted(chains.items())))
    print("no top witness: landing entry reading (P below k, nu2(P)-k):", dict(sorted(land_val.items())))
    print("examples (no top witness) by changes:", {k2: v2 for k2, v2 in sorted(examples.items())})

if __name__ == '__main__':
    main()
