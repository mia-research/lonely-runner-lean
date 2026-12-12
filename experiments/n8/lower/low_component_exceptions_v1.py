"""Rule-10 listing for the covered residual class, primitive multisets in 1..N: every case needing
dyadic scale k+3, and the first 10 cases whose cascade landing is a single point (with the least
dyadic scale and its witness). Exact integers. Usage: python3 ... N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from low_component_census_v1 import nu2, cascade, top_witness, components
from low_component_covered_v1 import witness_D, interval

N = int(sys.argv[1]) if len(sys.argv) > 1 else 28
need3 = []; singles = []; nsing = 0
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    low = [x for x in vs if x < k]
    if not low or not any(len(c) >= 4 for c in components(low)): continue
    if top_witness(Ks, k) is not None: continue
    j = next(j for j in range(k + 1, k + 8) if witness_D(Ks, 2 ** j) is not None)
    u = witness_D(Ks, 2 ** j)
    a, b, ch = cascade(Ks); L, U = interval(Ks, a, b)
    single = U[0] * L[1] == L[0] * U[1]
    if j - k == 3: need3.append((Ks, k, vs, f"{u}/{2 ** (j + 3)}", f"landing {a}/{b}", ch))
    if single:
        nsing += 1
        if len(singles) < 10: singles.append((Ks, k, f"landing {a}/{b} single point, changes {ch}", f"j-k={j-k} witness {u}/{2 ** (j + 3)}"))
print(f"N={N}: cases needing scale k+3: {len(need3)}")
for r in need3: print("  ", r)
print(f"single-point landings: {nsing}; first 10:")
for r in singles: print("  ", r)
