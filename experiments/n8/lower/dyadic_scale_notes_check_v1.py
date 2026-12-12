"""Exact checks of five owner-supplied external notes (2026-12-12, ~/Downloads):
"What the 104 rational-wall exceptions actually do", "Phi-eight scale lifting and missing-sign
classes", "Cascade first landing versus later relay words", "Three-exception dyadic window and
period-crossing obstruction", "Perfect four-way tilings and separated valuation layers".
Fractions only (rule 2). Readings are positive integers; threshold 1/8.
"""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, combinations, product
from math import floor
import random

N8 = 8

def clear(K, t):
    x = K * t - floor(K * t)
    return Fr(1, 8) <= x <= Fr(7, 8)

def lonely(Ks, t):
    return all(clear(K, t) for K in Ks)

def next_open(K, t):
    """next lower-band opening strictly after a blocked instant t"""
    m = floor(K * t); x = K * t - m
    if x < Fr(1, 8):
        return Fr(8 * m + 1, 8 * K)
    return Fr(8 * (m + 1) + 1, 8 * K)

def cascade(Ks, cap=10000):
    t = Fr(1, 8 * min(Ks)); chain = [t]
    for _ in range(cap):
        bl = [K for K in Ks if not clear(K, t)]
        if not bl:
            return chain
        t = max(next_open(K, t) for K in bl); chain.append(t)
        if t >= 1:
            return chain
    return None

def earliest_lonely(Ks):
    cands = sorted({Fr(8 * m + 1, 8 * K) for K in Ks for m in range(K)})
    for t in cands:
        if 0 < t < 1 and lonely(Ks, t):
            return t
    return None

def interval(Ks, t):
    w = {K: floor(K * t) for K in Ks}
    L = max(Fr(8 * w[K] + 1, 8 * K) for K in Ks); U = min(Fr(8 * w[K] + 7, 8 * K) for K in Ks)
    return L, U

def nu2(K):
    s = 0
    while K % 2 == 0:
        K //= 2; s += 1
    return s

def clr(K, u, D):
    r = (u * K) % (8 * D)
    return D <= r <= 7 * D

out = []
P = out.append

P("== cascade first landings (note 'Cascade first landing') ==")
for Ks in [(2,2,5,8,12,17,23), (1,2,3,4,5,7,8), (1,6,14,15,4,8,16), (16,32,49,66,84,103,123)]:
    ch = cascade(Ks); T = ch[-1]
    L, U = interval(Ks, T)
    P(f"{Ks}: chain {' -> '.join(str(c) for c in ch)}; changes {len(ch)-1}; landing lonely {lonely(Ks,T)}; "
      f"equals earliest lonely lower-edge time {T == earliest_lonely(Ks)}; interval [{L}, {U}] width {U-L}")
P("near miss: lonely at 9/40: %s, interval at 9/40: %s" % (lonely((2,2,5,8,12,17,23), Fr(9,40)), interval((2,2,5,8,12,17,23), Fr(9,40))))

P("== scale-2 examples (note 'Phi-eight scale lifting') ==")
for Ks, u, D in [((2,2,5,8,12,17,23),5,2), ((4,8,13,18,24,31,39),3,2), ((1,2,3,4,5,7,8),11,8), ((1,3,4,12,16,48,128),35,32)]:
    P(f"{Ks} u={u} D={D}: residues {[ (u*K)%(8*D) for K in Ks]} all clear {all(clr(K,u,D) for K in Ks)}")
P("(1,2,3,4,5,7,8) any odd u at D=2: %s" % any(all(clr(K,u,2) for K in (1,2,3,4,5,7,8)) for u in range(1,16,2)))

P("== scale-2 theorem, exhaustive: 7-multisets of readings 1..20 ==")
bad = 0; tot = 0
for Ks in combinations_with_replacement(range(1, 21), 7):
    tot += 1
    lhs = any(all(clr(K, u, 2) for K in Ks) for u in range(1, 16, 2))
    odd_cls = {min(K % 16, 16 - K % 16) for K in Ks if K % 2 == 1}
    rhs = all(K % 16 != 0 for K in Ks) and len(odd_cls) < 4
    bad += (lhs != rhs)
P(f"multisets {tot}, disagreements {bad}")

P("== blocker count table (note 'Three-exception') ==")
bad = 0; cnt = 0
for k in range(0, 6):
    D = 2 ** k
    for K in range(1, 600):
        s = nu2(K); b = sum(1 for u in range(1, 8 * D, 2) if not clr(K, u, D)); cnt += 1
        exp = D if s < k else (0 if s <= k + 2 else 4 * D)
        bad += (b != exp)
P(f"(K <= 599, k <= 5): cases {cnt}, mismatches {bad}")

P("== separated overlap |B_A ∩ B_B| = D/4 when t - s >= 2, t < k ==")
bad = 0; cnt = 0
for k in range(2, 6):
    D = 2 ** k
    for A in range(1, 130):
        for B in range(1, 130):
            s, t = nu2(A), nu2(B)
            if s < t < k and t - s >= 2:
                cnt += 1
                ov = sum(1 for u in range(1, 8 * D, 2) if not clr(A, u, D) and not clr(B, u, D))
                bad += (ov != D // 4)
P(f"pairs {cnt}, mismatches {bad}")

P("== four-high theorem, exhaustive 7-multisets 1..24 and random ==")
def four_high_applies(Ks):
    v = max(nu2(K) for K in Ks)
    if v <= 2: return True
    return sum(1 for K in Ks if v - 2 <= nu2(K)) >= 4
bad = 0; app = 0
for Ks in combinations_with_replacement(range(1, 25), 7):
    if four_high_applies(Ks):
        app += 1
        v = max(nu2(K) for K in Ks); k = max(0, v - 2); D = 2 ** k
        if not any(all(clr(K, u, D) for K in Ks) for u in range(1, 8 * D, 2)):
            bad += 1
P(f"exhaustive 1..24: applicable {app}, failures {bad}")
random.seed(12122026)
bad = 0; app = 0
for _ in range(20000):
    Ks = tuple(random.randint(1, 4096) for _ in range(7))
    if four_high_applies(Ks):
        app += 1
        v = max(nu2(K) for K in Ks); k = max(0, v - 2); D = 2 ** k
        if not any(all(clr(K, u, D) for K in Ks) for u in range(1, 8 * D, 2)):
            bad += 1
P(f"random 1..4096 (seed 12122026, 20000 draws): applicable {app}, failures {bad}")

P("== perfect quartet valuation shapes, exhaustive quartets with valuations < k, entries < 8D ==")
for k in (2, 3):
    D = 2 ** k; shapes = {}
    for Q in combinations(range(1, 8 * D), 4):
        if any(nu2(K) >= k for K in Q): continue
        cover = [sum(1 for K in Q if not clr(K, u, D)) for u in range(1, 8 * D, 2)]
        if all(c == 1 for c in cover):
            sh = tuple(sorted(nu2(K) for K in Q)); shapes[sh] = shapes.get(sh, 0) + 1
    P(f"k={k} D={D}: perfect tilings by valuation shape {shapes}")
P("(1,6,14,15) at D=4 tiles: %s" % all(sum(1 for K in (1,6,14,15) if not clr(K,u,4)) == 1 for u in range(1,32,2)))
P("(1,6,14,15,4,8,16) any odd u at D=4: %s" % any(all(clr(K,u,4) for K in (1,6,14,15,4,8,16)) for u in range(1,32,2)))

P("== layered corollary: random vectors whose consecutive-valuation components have <= 3 readings ==")
def comps_ok(Ks):
    v = max(nu2(K) for K in Ks); k = max(0, v - 2)
    lv = sorted(nu2(K) for K in Ks if nu2(K) < k)
    if not lv: return True
    comp = [lv[0]]; sizes = []
    for x in lv[1:]:
        if x - comp[-1] <= 1: comp.append(x)
        else: sizes.append(len(comp)); comp = [x]
    sizes.append(len(comp))
    return max(sizes) <= 3
bad = 0; app = 0
for _ in range(20000):
    Ks = tuple(random.choice([1,3,5,7]) * 2 ** random.randint(0, 9) for _ in range(7))
    if comps_ok(Ks):
        app += 1
        v = max(nu2(K) for K in Ks); k = max(0, v - 2); D = 2 ** k
        if not any(all(clr(K, u, D) for K in Ks) for u in range(1, 8 * D, 2)):
            bad += 1
P(f"random odd*2^e (e <= 9): applicable {app}, failures {bad}")

print("\n".join(out))
