"""Two checks on the dyadic top-scale witnesses, primitive multisets of seven readings in 1..N.
(1) Which phi(8) classes the clear odd numerators use: u mod 8 in {1,3,5,7}; up to the mirror u <-> -u
    the pairs {1,7} and {3,5}. Counts cases where only one mirror pair is available.
(2) Strictness: at a clear odd numerator u/2^(k+3), every reading strictly inside [2^k, 7*2^k]
    (needed for lonely_nbhd_of_strict). [P] claim: if no reading has valuation exactly k, every clear
    odd numerator is strict. Checks the claim and counts cases (with a reading at valuation k) where
    no strict witness exists although a witness does. Exact integers. Usage: python3 ... N"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2

N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
pairs = Counter(); strict = Counter(); claim_bad = 0
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    D = 2 ** k; M = 8 * D
    clear = []; strict_u = []
    for u in range(1, M, 2):
        rs = [(u * K) % M for K in Ks]
        if all(D <= r <= 7 * D for r in rs):
            clear.append(u)
            if all(D < r < 7 * D for r in rs): strict_u.append(u)
    if not clear: continue
    ps = frozenset('1,7' if u % 8 in (1, 7) else '3,5' for u in clear)
    pairs[tuple(sorted(ps))] += 1
    atk = any(x == k for x in vs)
    if not atk and len(strict_u) != len(clear): claim_bad += 1
    strict[(atk, bool(strict_u))] += 1
print(f"N={N}: cases with a top-scale witness, by mirror pairs of phi(8) classes available: {dict(pairs)}")
print(f"strictness claim (no reading at valuation k => every witness strict): violations {claim_bad}")
print(f"(some reading at valuation k, a strict witness exists): {dict(strict)}")
