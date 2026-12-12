"""Rule 10 for the isolated landings of the dyadic family (E1059). For each realisable primitive multiset in 1..N with
the four_high_nbhd hypotheses whose landing L is an isolated lonely point: (i) which reading exits at L (8j+1)/(8K)
and which enters at L (8j'-1)/(8K'); (ii) check the integer equation K'(8j+1) = K(8j'-1); (iii) the dyadic instant
(first clear odd u/2^(k+3)) and whether it is strictly clear. Exact. Usage: python3 nbhd_landing_isolated_v1.py N"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2, cascade
from nbhd_landing_v1 import right_end, first_clear_odd

N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
n = 0; eq_ok = 0; dy_strict = 0; pairs = Counter(); Ls = Counter(); ex = []
for Ks in combinations_with_replacement(range(1, N + 1), 7):
    if reduce(gcd, Ks) != 1 or any(Ks.count(x) > 2 for x in set(Ks)): continue
    vs = [nu2(K) for K in Ks]; k = max(0, max(vs) - 2)
    if not (sum(1 for x in vs if x < k) <= 3 and all(x != k for x in vs)): continue
    a, b, _ = cascade(Ks); L = F(a, b)
    if right_end(Ks, L) > L: continue
    n += 1
    exits = [K for K in Ks if ((K * L) - F(1, 8)).denominator == 1]
    entries = [K for K in Ks if ((K * L) + F(1, 8)).denominator == 1]
    ok = bool(exits and entries) and all(Kp * (8 * (K * L - F(1, 8)) + 1) == K * (8 * (Kp * L + F(1, 8)) - 1)
                                          for K in exits for Kp in entries)
    eq_ok += ok
    D = first_clear_odd(Ks, k); M = 2 ** (k + 3)
    st = all(2 ** k < (D.numerator * K) % M < 7 * 2 ** k for K in Ks); dy_strict += st
    pairs[(tuple(sorted(set(exits))), tuple(sorted(set(entries))))] += 1; Ls[L] += 1
    if len(ex) < 5: ex.append((Ks, L, sorted(set(exits)), sorted(set(entries)), D))
print(f"N={N}: family members with an isolated landing {n}; exit/entry coincidence with the integer equation {eq_ok}; "
      f"dyadic instant strictly clear {dy_strict}")
print(f"  landings: {dict(Ls)}")
print(f"  (exiting readings, entering readings): {dict(pairs.most_common(12))}")
print(f"  examples (readings, L, exits, entries, dyadic instant): {ex}")
