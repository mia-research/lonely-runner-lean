"""Rule-10 shapes of the covered residual cases that need dyadic scale k+3, primitive multisets of
seven readings in 1..N: valuation profile (sorted 2-adic valuations), k, and pairs differing in one
reading. Exact integers. Usage: python3 ... N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2, top_witness, components
from low_component_covered_v1 import witness_D

N = int(sys.argv[1]) if len(sys.argv) > 1 else 36
rows = []
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    low = [x for x in vs if x < k]
    if not low or not any(len(c) >= 4 for c in components(low)): continue
    if top_witness(Ks, k) is not None: continue
    if witness_D(Ks, 2 ** (k + 1)) is not None or witness_D(Ks, 2 ** (k + 2)) is not None: continue
    rows.append((Ks, k, tuple(sorted(vs))))
print(f"N={N}: cases needing scale k+3 or more: {len(rows)}")
print("by (k, sorted valuations):", dict(Counter((k, p) for _, k, p in rows)))
for r in rows: print("  ", r)
