"""Where the cascade lands, and whether nearby arrangements land nearby (E1059).
For seven positive integer readings: landing L (cascade from 1/(8 min K), exits (8j+1)/(8K)), the right end R of
the lonely component containing L (least block entry (8j-1)/(8K) >= L; an entry at L itself gives width 0), width R - L. [P] (note §): L(v) is lower semicontinuous; it is continuous at v iff R > L.
Population: primitive multisets in 1..N realisable for one subject (each value at most twice) meeting four_high at
the top scale k = v-2 with no reading at valuation k (the hypotheses of DyadicNbhdN.four_high_nbhd); and, for
contrast, all realisable primitive multisets. Exact rationals. Usage: python3 nbhd_landing_v1.py N"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, ceil
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2, cascade

def right_end(Ks, L):
    # least t > L at which some reading enters a block: K t = j - 1/8 with j integer; i.e. t = (8j-1)/(8K) > L
    best = None
    for K in Ks:
        x = K * L                                  # least j with j - 1/8 >= x: a block entry at L counts
        j = ceil(x + F(1, 8))
        t = F(8 * j - 1, 8 * K)
        if best is None or t < best: best = t
    return best

def first_clear_odd(Ks, k):
    M = 2 ** (k + 3)
    for u in range(1, M, 2):
        if all(2 ** k <= (u * K) % M <= 7 * 2 ** k for K in Ks): return F(u, M)
    return None

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    st = {"fam": Counter(), "all": Counter()}; ex = {"fam": [], "all": []}; ratio = Counter()
    for Ks in combinations_with_replacement(range(1, N + 1), 7):
        if reduce(gcd, Ks) != 1 or any(Ks.count(x) > 2 for x in set(Ks)): continue
        a, b, ch = cascade(Ks); L = F(a, b); R = right_end(Ks, L)
        pos = R > L
        st["all"][pos] += 1
        if not pos and len(ex["all"]) < 4: ex["all"].append((Ks, L))
        vs = [nu2(K) for K in Ks]; k = max(0, max(vs) - 2)
        if sum(1 for x in vs if x < k) <= 3 and all(x != k for x in vs):
            st["fam"][pos] += 1
            if not pos and len(ex["fam"]) < 4: ex["fam"].append((Ks, L))
            D = first_clear_odd(Ks, k)
            ratio["L < dyadic" if L < D else ("L = dyadic" if L == D else "L > dyadic")] += 1
    print(f"N={N}")
    for key in ("fam", "all"):
        print(f"  {key}: landing component of positive width {st[key][True]}, landing an isolated point {st[key][False]};"
              f" examples of isolated landings {ex[key]}")
    print(f"  family: landing vs first clear dyadic instant at scale k: {dict(ratio)}")

if __name__ == "__main__":
    main()
