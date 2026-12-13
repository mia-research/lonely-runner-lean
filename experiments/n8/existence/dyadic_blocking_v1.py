"""Why classes of two or more runners force a later dyadic level (E1082 Rule 10 item), exact, 7-subsets of [1,30].

At t = k/2^b (k odd), speed d = 2^v u with L = b - v >= 4 is blocked exactly when u k mod 2^L lies in
W_L = {odd x : x < 2^(L-3) or x > 7 * 2^(L-3)}, i.e. k in u^(-1) W_L: 2^(L-3) of the 2^(L-1) odd residues, a
quarter.  As a subset of the odd residues mod 2^M (M >= L) it is still a quarter.
(A) UNION BOUND: if at level b at most three speeds have L >= 4 (and none has L <= 0), the blocked k cover at most
    3/4 of the odd residues, so some odd k/2^b is lonely.  Check: never fails.
(B) Profile (v_max - v, runners) = ((3, 4),) at b0 = v_max + 1: the four decided speeds have L = 4 and W_4 = {1, 15};
    they cover every odd residue mod 16 iff their u mod 16 lie in four different pairs {x, -x}.  Check: the set
    fails at b0 exactly then.
(C) For each set needing b > b0: at each level b0..b, the number of decided speeds, the sum of their blocked
    fractions (count / 4) and the fraction of odd residues actually blocked (the union)."""
import itertools
from collections import Counter
from fractions import Fraction as F
def nu2(d):
    v = 0
    while d % 2 == 0: d //= 2; v += 1
    return v
def blocked_set(d, b):
    v = nu2(d); u = d >> v; L = b - v; P = 2 ** b
    if L <= 0: return None                       # blocked at every k
    if L <= 3: return set()
    Q = 2 ** L
    return {k for k in range(1, P, 2) if not (Q <= 8 * (u * k % Q) <= 7 * Q)}
def level_stats(S, b):
    bs = [blocked_set(d, b) for d in S]
    if any(x is None for x in bs): return None
    dec = sum(1 for x in bs if x); U = set().union(*bs)
    return dec, F(sum(len(x) for x in bs), 2 ** (b - 1)), F(len(U), 2 ** (b - 1))
A_tot = A_bad = 0; B_tot = B_agree = 0; C = Counter(); deep = []
for S in itertools.combinations(range(1, 31), 7):
    vs = {d: nu2(d) for d in S}; vmax = max(vs.values()); b0 = vmax + 1
    st0 = level_stats(S, b0)
    if st0[0] <= 3:
        A_tot += 1; A_bad += (st0[2] == 1)
    prof = tuple(sorted(Counter(vmax - vs[d] for d in S if vs[d] <= vmax - 3).items()))
    if prof == ((3, 4),):
        B_tot += 1
        us = [d >> vs[d] for d in S if vs[d] == vmax - 3]
        pairs = len({min(u % 16, (-u) % 16) for u in us})
        B_agree += ((pairs == 4) == (st0[2] == 1))
    if st0[2] == 1:
        b = b0; row = []
        while True:
            st = level_stats(S, b); row.append((b - b0, st[0], str(st[1]), str(st[2])))
            if st[2] < 1: break
            b += 1
        C[(b - b0, prof)] += 1
        if b - b0 == 3: deep.append((S, row))
print(f"(A) sets with at most three decided speeds at b0: {A_tot}; of these fully blocked at b0: {A_bad}")
print(f"(B) profile ((3,4),): {B_tot} sets; 'fails at b0' agrees with 'four distinct pairs mod 16' in {B_agree}")
print("(C) depth needed, by profile (top 15):")
for (j, p), c in C.most_common(15): print("    depth", j, p, c)
print("    the 24 sets needing b0 + 3, with (depth, decided speeds, sum of quarters, blocked fraction) per level:")
for S, row in deep: print("     ", S, row)
