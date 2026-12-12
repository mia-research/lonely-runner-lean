"""Necessary conditions for a point-only seven-reading set at order eight (E1061), checked exactly.
[P] If a top-scale odd numerator u is clear (scale k = max(0, v-2), M = 2^(k+3)), the lonely component at u/M is a single
point only if valuation-k readings with odd part = u and = -u (mod 8) both exist (WALLS_REPORT_v1 Q1 edge rule). A point-only
set has no strictly clear instant, so every clear top-scale u must be a single point.
This script counts, over primitive multisets in 1..N: (A) no clear top-scale u; (B) some clear u, all of them single points;
(C) some clear u with positive width (not point-only). Point-only sets lie in A or B. Usage: python3 pointonly_necessary_v1.py N"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from low_component_census_v1 import nu2
N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
A = B = C = 0; Bfour = 0
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; k = max(0, max(vs) - 2); M = 2 ** (k + 3)
    odd8 = {(K >> k) % 8 for K, v in zip(Ks, vs) if v == k}
    clear = [u for u in range(1, M, 2) if all(2 ** k <= (u * K) % M <= 7 * 2 ** k for K in Ks)]
    if not clear: A += 1; continue
    if all((u % 8) in odd8 and ((-u) % 8) in odd8 for u in clear):
        B += 1; Bfour += (odd8 >= {1, 3, 5, 7})
    else: C += 1
print(f"N={N}: (A) no clear top-scale u {A}; (B) clear u all single points {B}, of which all four odd classes present at "
      f"valuation k {Bfour}; (C) a clear u of positive width {C}")
