"""Exact checks (Fraction) of two colleague notes of 2026-12-13, relayed 2026-12-14:
"Finite escape from phase locking - real insertion without density" and
"The phase-locked kernel - prime support and two-sided GRID anchors".
Threshold rho = 1/n; a reading q is safe at t iff circDist(q t) >= 1/n.  Readings are differences from a subject of
positive speed; no runner is at speed 0.
A  the resistant core (1, 18, 34, 39, 55), n = 6: anchor, corridor, four anchors, integer add-ons 2..27.
B  AP (1,2,3,4,5), n = 6: two-sided anchors 1/6, 5/6 and the right-exit-only maxima (1/8 deleting 5, 1/4 deleting 1).
C  the excess family (1, ..., n-1, n + delta): exact first safe time against min{x in S_n : x >= 1/(n delta)}.
D  place test, order six: integer 5-sets from [1, 24] with a deletion core of gcd g > 1.  The cascade's landing is
   the first lonely time (Lean: first_isolation_of_fixed, isolated_of_lonely).  Compared with the lift place
   L = t0 + m/g, t0 the core's first safe time, m the first lift at which the deleted reading is safe."""
import itertools, math
from fractions import Fraction as F
from collections import Counter
from math import gcd
from functools import reduce

def cd(x): f = x - math.floor(x); return min(f, 1 - f)
def safe_iv(q, n, lo, hi):
    out = []; k = math.floor(lo * q) - 1
    while True:
        a = (k + F(1, n)) / q; z = (k + 1 - F(1, n)) / q
        if a > hi: break
        if max(a, lo) <= min(z, hi): out.append((max(a, lo), min(z, hi)))
        k += 1
    return out
def inter(A, B):
    out = []; i = j = 0
    while i < len(A) and j < len(B):
        lo = max(A[i][0], B[j][0]); hi = min(A[i][1], B[j][1])
        if lo <= hi: out.append((lo, hi))
        if A[i][1] < B[j][1]: i += 1
        else: j += 1
    return out
def safe_set(qs, n, lo, hi):
    cur = [(F(lo), F(hi))]
    for q in sorted(qs, reverse=True):
        cur = inter(cur, safe_iv(q, n, lo, hi))
        if not cur: break
    return cur
def first_safe(qs, n, start=F(0)):
    lo = F(start)
    while True:
        S = [p for p in safe_set(qs, n, lo, lo + 1) if p[1] > 0]
        if S: return max(S[0][0], lo) if S[0][0] > 0 else S[0][0]
        lo += 1
def is_safe(qs, n, t): return all(cd(q * t) >= F(1, n) for q in qs)

print("A. core (1,18,34,39,55), n = 6")
C = [1, 18, 34, 39, 55]; n = 6
an = [F(61, 330), F(43, 204), F(103, 330), F(11, 30)]
print("   anchors safe:", [is_safe(C, n, t) for t in an])
cor = safe_set(C, n, F(61, 330), F(13, 66))
print("   corridor [61/330, 13/66] is one safe piece:", cor == [(F(61, 330), F(13, 66))], " length", F(13, 66) - F(61, 330))
print("   safe set of the core in [0,1]:", [(str(a), str(z)) for a, z in safe_set(C, n, 0, 1)])
worst = None
for b in range(2, 28):
    if b in C: continue
    sep = max(cd(b * (s - t)) for s, t in itertools.combinations(an, 2))
    worst = sep if worst is None else min(worst, sep)
    direct = any(is_safe(C + [b], n, t) for t in an)
    if not direct or sep < F(1, 3): print("   b =", b, "sep", sep, "an anchor safe for all:", direct)
print("   least over b of the largest anchor-pair separation:", worst, ">= 4/11:", worst >= F(4, 11))
print("   core plus b lonely for every integer b in 2..60 (direct):",
      all(first_safe(C + [b], n) is not None for b in range(2, 61) if b not in C))

print("B. AP (1,2,3,4,5), n = 6")
for q in (5, 1):
    core = [x for x in (1, 2, 3, 4, 5) if x != q]
    S = safe_set(core, 6, 0, 1)
    rights = sorted(set(z for a, z in S if z < 1))
    lefts = sorted(set(a for a, z in S if a > 0))
    mr = max(cd(q * (s - t)) for s, t in itertools.combinations(rights, 2)) if len(rights) > 1 else None
    both = sorted(set(rights) | set(lefts))
    mb = max(cd(q * (s - t)) for s, t in itertools.combinations(both, 2))
    print(f"   delete {q}: core safe pieces {[(str(a), str(z)) for a, z in S]}")
    print(f"     right exits {[str(x) for x in rights]}, max {q}-phase separation {mr}; with left edges {mb}")

print("C. excess family (1..n-1, n+delta)")
bad = 0; tot = 0
for nn in range(4, 9):
    S_units = [F(k, nn) for k in range(1, nn) if gcd(k, nn) == 1]
    for K in list(range(1, 25)) + [F(7, 3), F(10, 7), F(99, 100)]:
        delta = F(1, K) if isinstance(K, int) else 1 / F(K)
        if not (0 < delta <= 1): continue
        qs = list(range(1, nn)) + [nn + delta]
        t = first_safe(qs, nn)
        thr = 1 / (nn * delta); m = math.floor(thr)
        cands = [m + u for m0 in (m - 1, m, m + 1) for u in [m0 - m + x for x in S_units]]
        form = min(x for x in (F(m0) + u for m0 in (m - 1, m, m + 1) for u in S_units) if x >= thr)
        tot += 1; bad += (t != form)
print(f"   {tot} cases (n = 4..8, delta = 1/K and three others): formula differs in {bad}")

print("D. place test, order six, integer 5-sets from [1, 24] with an imprimitive deletion core")
cnt = Counter(); ex = []
for S in itertools.combinations(range(1, 25), 5):
    if reduce(gcd, S) != 1: continue
    land = first_safe(list(S), 6)
    best = None
    for q in S:
        core = [x for x in S if x != q]; g = reduce(gcd, core)
        if g == 1: continue
        t0 = first_safe(core, 6); P = F(1, g); m = 0
        while not is_safe([q], 6, t0 + m * P): m += 1
        L = t0 + m * P
        best = L if best is None else min(best, L)
    if best is None: cnt["kernel (every deletion core primitive)"] += 1; continue
    if land == best: cnt["landing = least lift place"] += 1
    else:
        cnt["landing earlier than every lift place"] += 1
        if len(ex) < 6: ex.append((S, land, best))
for k, v in cnt.items(): print("  ", k, v)
for S, land, best in ex: print("     e.g.", S, "landing", land, "least lift place", best)
