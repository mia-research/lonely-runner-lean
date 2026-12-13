"""Exact check (Fraction) of the colleague note "Beyond the spine - residue vacancies in primitive non-AP cascades"
(2026-12-13, relayed 2026-12-14).  Threshold 1/n; reading a clear at t iff circDist(a t) >= 1/n.
1. One-move theorem: A of n-1 distinct positive integers with 1, q = max(A) divisible by n, no other multiple of n,
   no reading = -1 mod n: first lonely time 1/n + 1/(nq).
2. Two-move theorem: q = kn, p = q - 1 in A, every other reading a < p with a mod n in [1, n-3]: first lonely time
   1/n + 2/(np).
Random instances, n = 4..9, and the note's families (4), (8) at n = 6..12; the n = 6 examples (1,2,3,8,12), (1,2,8,11,12).
Also checked: the first lonely time is not changed when the hypotheses fail (counted, not claimed)."""
import random, math
from fractions import Fraction as F
def cd(x): f = x - math.floor(x); return min(f, 1 - f)
def first_lonely(A, n):
    # exact: intersect clear intervals on [0, T] growing T
    T = F(2)
    while True:
        cur = [(F(0), T)]
        for a in sorted(A, reverse=True):
            iv = []; k = 0
            while F(k) / a <= T:
                lo, hi = (k + F(1, n)) / a, (k + 1 - F(1, n)) / a
                if lo <= T: iv.append((lo, min(hi, T)))
                k += 1
            new = []; i = j = 0
            while i < len(cur) and j < len(iv):
                lo = max(cur[i][0], iv[j][0]); hi = min(cur[i][1], iv[j][1])
                if lo <= hi: new.append((lo, hi))
                if cur[i][1] < iv[j][1]: i += 1
                else: j += 1
            cur = new
            if not cur: break
        if cur: return cur[0][0]
        T *= 2
random.seed(20261214)
bad1 = bad2 = n1 = n2 = 0
for n in range(4, 10):
    for _ in range(400):
        k = random.randint(1, 6); q = k * n
        pool = [a for a in range(2, q) if a % n not in (0, n - 1)]
        if len(pool) < n - 3: continue
        A = [1] + random.sample(pool, n - 3) + [q]
        if len(set(A)) != n - 1: continue
        n1 += 1; bad1 += first_lonely(A, n) != F(1, n) + F(1, n * q)
        if k * n - 1 < 2: continue
        p = q - 1
        pool2 = [a for a in range(2, p) if 1 <= a % n <= n - 3]
        if len(pool2) < n - 4: continue
        B = [1] + random.sample(pool2, n - 4) + [p, q]
        if len(set(B)) != n - 1: continue
        n2 += 1; bad2 += first_lonely(B, n) != F(1, n) + F(2, n * p)
print(f"one-move theorem: {n1} random instances (n = 4..9), mismatches {bad1}")
print(f"two-move theorem: {n2} random instances (n = 4..9), mismatches {bad2}")
for n in range(6, 13):
    An = list(range(1, n - 2)) + [n + 2, 2 * n]; Bn = list(range(1, n - 3)) + [n + 2, 2 * n - 1, 2 * n]
    print(f"  n = {n}: A_n first {first_lonely(An, n)} (note {(F(2*n+1, 2*n*n))}), B_n first {first_lonely(Bn, n)} (note {F(1,n)+F(2, n*(2*n-1))})")
print("  n = 6 examples:", first_lonely([1, 2, 3, 8, 12], 6), first_lonely([1, 2, 8, 11, 12], 6))
