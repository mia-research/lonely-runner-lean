"""Covered cases of the residual class (no clear odd numerator at the top scale k = v - 2):
landing interval width, least dyadic scale j >= k with a clear odd numerator, and least odd q with a
clear odd numerator over 8 * 2^k * q. Exact integer arithmetic. Usage: python3 ... N
"""
import sys
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
from collections import Counter
sys.path.insert(0, '.')
from low_component_census_v1 import nu2, clear_frac, cascade, top_witness, components

N = int(sys.argv[1]) if (len(sys.argv) > 1 and __name__ == '__main__') else 20

def witness_D(Ks, D):
    M = 8 * D
    for u in range(1, M, 2):
        if all(D <= (u * K) % M <= 7 * D for K in Ks):
            return u
    return None

def interval(Ks, a, b):
    L = (a, b); U = None
    for K in Ks:
        m = (K * a) // b
        lo = (8 * m + 1, 8 * K); hi = (8 * m + 7, 8 * K)
        if lo[0] * L[1] > L[0] * lo[1]: L = lo
        if U is None or hi[0] * U[1] < U[0] * hi[1]: U = hi
    return L, U

def main():
    width0 = Counter(); jmin = Counter(); qmin = Counter(); cnt = 0
    ex_q = {}
    for Ks in combinations_with_replacement(range(1, N + 1), 7):
        if reduce(gcd, Ks) != 1: continue
        vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
        low = [x for x in vs if x < k]
        if not low or not any(len(c) >= 4 for c in components(low)): continue
        if top_witness(Ks, k) is not None: continue
        cnt += 1
        a, b, ch = cascade(Ks)
        L, U = interval(Ks, a, b)
        width0[U[0] * L[1] == L[0] * U[1]] += 1
        j = next((j for j in range(k, k + 8) if witness_D(Ks, 2 ** j) is not None), None)
        jmin[None if j is None else j - k] += 1
        q = next((q for q in range(3, 64, 2) if witness_D(Ks, 2 ** k * q) is not None), None)
        qmin[q] += 1
        if q not in ex_q: ex_q[q] = Ks
    print(f"N={N}: covered cases {cnt}")
    print("landing interval is a single point:", dict(width0))
    print("least dyadic scale j - k with a clear odd numerator (j <= k+7):", dict(sorted(jmin.items(), key=lambda x: (x[0] is None, x[0]))))
    print("least odd q in 3..63 with a clear odd numerator over 8*2^k*q:", dict(sorted(qmin.items(), key=lambda x: (x[0] is None, x[0]))))
    print("examples by q:", dict(sorted(ex_q.items(), key=lambda x: (x[0] is None, x[0]))))

if __name__ == '__main__':
    main()
