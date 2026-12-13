"""Rule 10 for part D of phase_lock_notes_check_v1: the order-six integer 5-sets from [1, 24] with an imprimitive
deletion core whose landing (first lonely time) comes before every lift place t0 + m/g.
For each such set, for the deletion q attaining the least lift place: where does the landing lie in the core's safe set?
  same-piece : in the core-safe piece that starts at t0 (the reading q blocks t0 itself, not the whole piece)
  other-piece-first-period : in another core-safe piece before t0 + P
  later-period-other-piece : in a piece of a later period that is not the lift of t0's piece
  lift-piece : in the lift of t0's piece, t0 + mP < landing, with m below the lift index found
Exact (Fraction)."""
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


def pieces(qs, n, lo, hi): return safe_set(qs, n, lo, hi)
cnt = Counter(); byq = Counter(); ex = {}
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
        if best is None or L < best[0]: best = (L, q, core, g, t0, m)
    if best is None or land == best[0]: continue
    L, q, core, g, t0, m = best
    P = F(1, g)
    pc = pieces(core, 6, F(0), land + 1)
    piece0 = next(p for p in pc if p[0] <= t0 <= p[1])
    pl = next(p for p in pc if p[0] <= land <= p[1])
    k = math.floor((land - t0) / P) if land >= t0 else -1
    if pl == piece0: c = "same-piece (q blocks t0, not the whole piece)"
    elif land < t0 + P: c = "other piece, first period"
    else:
        lifted = (piece0[0] + k * P, piece0[1] + k * P)
        c = "lift of t0's piece" if pl == lifted or (lifted[0] <= land <= lifted[1]) else "other piece, later period"
    cnt[c] += 1
    ex.setdefault(c, (S, q, g, t0, land, L))
print("landing before every lift place, by where the landing lies (deletion with the least lift place):")
for c, v in cnt.most_common(): print(f"  {c}: {v}")
for c, (S, q, g, t0, land, L) in ex.items():
    print(f"  e.g. {c}: S = {S}, deleted q = {q}, g = {g}, t0 = {t0}, landing {land}, least lift place {L}")
