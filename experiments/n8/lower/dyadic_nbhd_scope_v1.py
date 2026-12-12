"""How many primitive seven-reading multisets in 1..N meet four_high_nbhd's hypotheses at the top
scale k = v - 2 (at most three readings of valuation < k, none of valuation exactly k; every
reading has valuation <= k+2 by the choice of k), and examples. Also restricted to multisets realisable as the
absolute readings of one subject of an injective arrangement (each value at most twice: +x and -x).
Exact integers. Usage: python3 ... N"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from low_component_census_v1 import nu2
N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
tot = fh = fhn = 0; ex = []; rt = rfh = rfhn = 0; rex = []
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    tot += 1
    real = all(Ks.count(x) <= 2 for x in set(Ks))
    rt += real
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    if sum(1 for x in vs if x < k) <= 3:
        fh += 1; rfh += real
        if all(x != k for x in vs):
            fhn += 1; rfhn += real
            if len(ex) < 6: ex.append(Ks)
            if real and len(rex) < 6: rex.append(Ks)
print(f"N={N}: primitive multisets {tot}; four_high at top scale {fh}; also no reading at valuation k {fhn}; examples {ex}")
print(f"   realisable (each value at most twice): {rt}; four_high {rfh}; also no reading at valuation k {rfhn}; examples {rex}")
