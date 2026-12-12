"""Seven-reading corollary of the four-low claim, on primitive multisets of seven readings in 1..N:
exactly four readings of valuation < k (k = v - 2), the other three of valuation in [k+1, k+2]
(none at k). Claim: a clear odd numerator at scale k or k+1. Also, for contrast, exactly four low
readings with at least one reading at valuation k: least scale with a clear odd numerator.
Exact integers. Usage: python3 ... N"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2
from low_component_covered_v1 import witness_D

N = int(sys.argv[1]) if len(sys.argv) > 1 else 36
hyp = Counter(); contrast = Counter(); bad = []; ex = {}
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    if sum(1 for x in vs if x < k) != 4: continue
    j = next((j for j in range(k, k + 6) if witness_D(Ks, 2 ** j) is not None), None)
    d = None if j is None else j - k
    if any(x == k for x in vs):
        contrast[d] += 1; ex.setdefault(('contrast', d), Ks)
    else:
        hyp[d] += 1; ex.setdefault(('hyp', d), Ks)
        if d is None or d > 1: bad.append(Ks)
print(f"N={N}: hypothesis (four low, none at k): least j - k {dict(sorted(hyp.items(), key=str))}; violations {len(bad)} {bad[:5]}")
print(f"contrast (four low, some reading at k): least j - k {dict(sorted(contrast.items(), key=str))}")
print("examples", ex)
