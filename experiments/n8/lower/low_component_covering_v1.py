"""What forces the top-scale covering in the residual class. For covered cases (no clear odd
numerator at k = v - 2): r = number of readings below k; perfect tiling (every odd numerator blocked
exactly once) or overlapping cover; T1 = the readings of valuation k - 1 alone cover (their odd
parts occupy all four signed classes mod 16). Checks the T1 rule exactly: a reading 2^(k-1) a is
blocked at odd u iff u a = +-1 mod 16. Exact integers. Usage: python3 ... N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2, top_witness, components

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
cnt = 0; tab = Counter(); rule_bad = 0; rule_n = 0
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    D = 2 ** k; M = 8 * D
    # T1 rule check on every reading of valuation k - 1
    for K, s in zip(Ks, vs):
        if k >= 1 and s == k - 1:
            a = K >> s
            for u in range(1, M, 2):
                rule_n += 1
                blocked = not (D <= (u * K) % M <= 7 * D)
                if blocked != ((u * a) % 16 in (1, 15)): rule_bad += 1
    low = [x for x in vs if x < k]
    if not low or not any(len(c) >= 4 for c in components(low)): continue
    if top_witness(Ks, k) is not None: continue
    cnt += 1
    lows = [K for K, s in zip(Ks, vs) if s < k]
    cover = [sum(1 for K in lows if not (D <= (u * K) % M <= 7 * D)) for u in range(1, M, 2)]
    perfect = all(c == 1 for c in cover)
    top1 = [K >> (k - 1) for K, s in zip(Ks, vs) if k >= 1 and s == k - 1]
    t1 = len({min(a % 16, 16 - a % 16) for a in top1}) == 4
    tab[(k, len(lows), perfect, t1)] += 1
print(f"N={N}: rule check (valuation k-1 blocked iff u a = +-1 mod 16): {rule_n} checks, {rule_bad} mismatches")
print(f"covered cases {cnt}; by (k, readings below k, perfect tiling, T1):")
for key, val in sorted(tab.items()):
    print("  ", key, val)
