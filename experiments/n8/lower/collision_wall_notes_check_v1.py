"""Exact checks of two external notes (owner-supplied, 2026-12-12): 'Collision-wall entry relays and
the remaining modular obstruction' and 'Eight-runner rational-wall relay on a distant path'.

Lonely at theta (integer readings K, order n): every (K_j theta mod 1) in [1/n, (n-1)/n].
1. Zero-cluster example (8,4,5,10,16,23,31), u = 5, theta = 41/64 (n = 8).
2. Near miss (2,2,5,8,12,17,23): theta = 41/64 fails (reading 17); theta = 9/40 lonely.
3. (1,2,3,4,5,7,8): none of (8m+1)/64 lonely; theta = 9/56 lonely (reentry lemma, u=1, U=7, D=8).
4. The path G=(1..8) -> W=(2,4,6,9,12,16,21,27): criterion (dagger) at all 81 reduced p/q, q <= 16,
   all 8 subjects (648 cases).
5. Criterion (dagger) <-> loneliness in one period, on all integer reading vectors with entries <= 12
   at n = 8 (brute force over the exact lonely set).
"""
from fractions import Fraction as F
from math import gcd
from functools import reduce
import itertools


def lonely(K, th, n):
    return all(F(1, n) <= (k * th) % 1 <= F(n - 1, n) for k in K)


def dagger(K, n):
    return any(all(ki <= (kj * (n * m + 1)) % (n * ki) <= (n - 1) * ki for kj in K)
               for ki in K for m in range(ki))


def lonely_period(K, n):
    """Exact: is the lonely set in [0,1) nonempty? Components via blocked windows."""
    iv = sorted((F(n * k - 1, n * d), F(n * k + 1, n * d)) for d in K for k in range(0, d + 1))
    cur = F(0)
    for l, r in iv:
        if r <= cur:
            continue
        if l >= cur and cur > 0:
            return True
        cur = max(cur, r)
    return cur < 1


n = 8
print("1.", lonely((8, 4, 5, 10, 16, 23, 31), F(41, 64), n))
K = (2, 2, 5, 8, 12, 17, 23)
print("2.", lonely(K, F(41, 64), n), (17 * F(41, 64)) % 1, lonely(K, F(9, 40), n))
K = (1, 2, 3, 4, 5, 7, 8)
print("3.", [lonely(K, F(8 * m + 1, 64), n) for m in range(8)], lonely(K, F(9, 56), n))
G, W = (1, 2, 3, 4, 5, 6, 7, 8), (2, 4, 6, 9, 12, 16, 21, 27)
cnt = ok = 0
for q in range(1, 17):
    for p in range(q + 1):
        if gcd(p, q) != 1:
            continue
        R = [q * G[k] + p * (W[k] - G[k]) for k in range(8)]
        for s in range(8):
            C = [abs(R[j] - R[s]) for j in range(8) if j != s]
            g = reduce(gcd, C)
            cnt += 1
            ok += dagger([c // g for c in C], n)
print(f"4. path walls: {cnt} subject cases, criterion holds in {ok}")
agree = tot = 0
for K in itertools.combinations_with_replacement(range(1, 13), 7):
    tot += 1
    agree += dagger(K, n) == lonely_period(K, n)
print(f"5. criterion vs exact lonely set, n=8, entries <= 12: {agree}/{tot} agree")
