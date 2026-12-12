"""Exact test of the external claim (Complete four-low tiling obstruction, 2026-12-12): four readings
of 2-adic valuation < k cannot block every odd numerator at scale D = 2^k AND at scale 2D.
Complete for each k <= KMAX: residues mod 2^(k+4) (enough for scales k and k+1), up to sign; one
reading of least valuation s normalised to 2^s by an odd multiplier (u -> u c permutes odd numerators).
Blocked at scale j: (u K) mod 2^(j+3) outside [2^j, 7*2^j]. Prints quartets covering both scales.
Also counts quartets covering scale D alone (the hypothesis), as a control that the search fires.
Usage: python3 four_low_two_scale_v1.py KMAX
"""
import sys
from itertools import combinations_with_replacement

def nu2(x):
    s = 0
    while x % 2 == 0: x //= 2; s += 1
    return s

def mask(r, j):
    M = 2 ** (j + 3); D = 2 ** j; m = 0
    for i, u in enumerate(range(1, M, 2)):
        if not (D <= (u * r) % M <= 7 * D): m |= 1 << i
    return m

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
for k in range(1, KMAX + 1):
    MOD = 2 ** (k + 4)
    cls = [r for r in range(1, MOD // 2 + 1) if nu2(r) < k]
    m0 = {r: mask(r, k) for r in cls}; m1 = {r: mask(r, k + 1) for r in cls}
    F0 = (1 << 2 ** (k + 2)) - 1; F1 = (1 << 2 ** (k + 3)) - 1
    both = 0; first = 0; ex = []
    for s in range(k):
        rest = [r for r in cls if nu2(r) >= s]
        for t in combinations_with_replacement(rest, 3):
            a = m0[2 ** s] | m0[t[0]] | m0[t[1]] | m0[t[2]]
            if a != F0: continue
            first += 1
            b = m1[2 ** s] | m1[t[0]] | m1[t[1]] | m1[t[2]]
            if b == F1:
                both += 1
                if len(ex) < 5: ex.append((2 ** s,) + t)
    print(f"k={k}: residues mod {MOD}; normalised quartets covering scale D: {first}; covering D and 2D: {both}; examples {ex}", flush=True)
