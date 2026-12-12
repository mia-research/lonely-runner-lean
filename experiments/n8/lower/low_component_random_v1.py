"""Covered residual cases at larger valuations: readings odd * 2^e, odd in 1..63, e in 0..6, seven per
draw, primitive (gcd 1). For draws outside four_high/layered with no clear odd numerator at the top
scale: least dyadic scale j - k with a clear odd numerator, landing a single point or not, cascade
changes. Exact integer arithmetic. Seed fixed. Usage: python3 ... DRAWS
"""
import sys, random
from math import gcd
from functools import reduce
from collections import Counter
from low_component_census_v1 import nu2, cascade, top_witness, components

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

random.seed(20261212)
DRAWS = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
resid = cov = 0; jmin = Counter(); single = Counter(); chains = Counter(); byk = Counter(); ex = {}
for _ in range(DRAWS):
    Ks = tuple(sorted(random.randrange(1, 64, 2) * 2 ** random.randint(0, 6) for _ in range(7)))
    if reduce(gcd, Ks) != 1: continue
    vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
    low = [x for x in vs if x < k]
    if not low or not any(len(c) >= 4 for c in components(low)): continue
    resid += 1
    if top_witness(Ks, k) is not None: continue
    cov += 1; byk[k] += 1
    j = next((j for j in range(k, k + 5) if witness_D(Ks, 2 ** j) is not None), None)
    jmin[None if j is None else j - k] += 1
    a, b, ch = cascade(Ks); chains[ch] += 1
    L, U = interval(Ks, a, b)
    sp = U[0] * L[1] == L[0] * U[1]; single[sp] += 1
    key = (j - k if j is not None else None, sp)
    if key not in ex: ex[key] = (Ks, f"{a}/{b}")
print(f"draws {DRAWS}: outside both theorems {resid}; covered at top scale {cov}; covered by k {dict(sorted(byk.items()))}")
print("least dyadic scale j - k with a clear odd numerator (j <= k+4):", dict(sorted(jmin.items(), key=lambda x: (x[0] is None, x[0]))))
print("landing a single point:", dict(single))
print("cascade changes:", dict(sorted(chains.items())))
print("examples (j-k, single point):", ex)
