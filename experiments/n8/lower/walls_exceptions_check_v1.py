"""Independent check of WALLS_REPORT_v1 R10-1 (E1059): the lonely set in (0,1] of the three named reading multisets,
computed as the intersection of each reading's clear set (exact intervals [(8j+1)/(8K), (8j+7)/(8K)])."""
from fractions import Fraction as F
def clear_ints(K):
    return [(F(8 * j + 1, 8 * K), F(8 * j + 7, 8 * K)) for j in range(K + 1)]
def intersect(A, B):
    out = []
    for a0, a1 in A:
        for b0, b1 in B:
            lo, hi = max(a0, b0), min(a1, b1)
            if lo <= hi: out.append((lo, hi))
    return sorted(out)
for Ks in [(1, 2, 3, 4, 5, 6, 7), (1, 2, 3, 4, 5, 7, 12), (1, 4, 5, 6, 7, 11, 13), (1, 2, 3, 4, 5, 6, 8)]:
    S = [(F(0), F(1))]
    for K in Ks: S = intersect(S, clear_ints(K))
    S = [(a, b) for a, b in S if 0 < a <= 1]
    print(Ks, [(str(a), str(b)) for a, b in S])
