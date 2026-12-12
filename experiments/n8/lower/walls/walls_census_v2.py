"""Wall class W of the top-scale dyadic witness (Order 8, exact; Brief A, 2026-12-12). Version 2.

v2 fixes v1: the reused `interval(Ks, a, b)` initialises its left end at the instant a/b, so it returns the
component intersected with [a/b, oo) (correct for a cascade landing, which is always a left end; wrong for
the left-edge case of Q1). v2 computes the full component with `component` below.

Objects. Seven positive integer readings K (absolute values) of one subject, primitive (gcd 1).
v = max 2-adic valuation, k = max(0, v-2), D = 2^k, M = 8D. Odd u < M: instant u/M.
Clear: D <= uK mod M <= 7D for every reading; strictly clear: both strict for every reading.
W: some odd u < M clear, none strictly clear.

Per W-member and clear u (Q1): readings at the left edge (residue D: clear to the right of u/M) and at the
right edge (residue 7D: clear to the left); the exact lonely component containing u/M,
  [max_K (8 m_K + 1)/(8K), min_K (8 m_K + 7)/(8K)],  m_K = floor(K u / M).
Cross-checks (against the [P] derivations in WALLS_REPORT_v1.md section 1):
  E1 every edge reading has valuation exactly k (strict_of_clr);
  E2 left-edge readings = {K : nu2(K)=k, K/2^k = u mod 8}; right-edge = {nu2(K)=k, K/2^k = -u mod 8};
  E3 component width 0 iff both edges are occupied; left-only => component = [u/M, R] with R > u/M;
     right-only => [L, u/M] with L < u/M.
Q2: members with some clear u of positive-width component vs members whose clear u are all points.
Q3 (all-point members): strictly clear odd numerator at scale k+1, k+2; positive-width lonely component
anywhere in (0,1] (exact sweep of the blocked open windows ((8j-1)/(8K),(8j+1)/(8K))); cascade landing
from 1/(8 min K) (reused `cascade`) and the width of its component (reused `interval`).
Populations: all primitive multisets of 7 readings in 1..N; realisable = each value at most twice.
Exact integers and Fraction only. Usage: python3 walls_census_v1.py N
"""
import sys, os
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd, lcm
from functools import reduce
from collections import Counter, defaultdict

LOWER = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, LOWER)
from low_component_census_v1 import nu2, cascade          # paid reuse (read only)
from low_component_covered_v1 import witness_D, interval  # paid reuse (read only)


def component(Ks, a, b):
    """Exact closed lonely component containing the lonely instant a/b: for each reading the clear interval
    [(8m+1)/(8K), (8m+7)/(8K)], m = floor(K a / b); intersection = [max lower, min upper]."""
    lo = None; hi = None
    for K in Ks:
        m = (K * a) // b
        l = F(8 * m + 1, 8 * K); h = F(8 * m + 7, 8 * K)
        if lo is None or l > lo: lo = l
        if hi is None or h < hi: hi = h
    return lo, hi


def strict_D(Ks, D):
    M = 8 * D
    for u in range(1, M, 2):
        if all(D < (u * K) % M < 7 * D for K in Ks):
            return u
    return None


def global_sweep(Ks):
    """Exact lonely set in [0,1]: complement of the open blocked windows. Returns (number of
    positive-width components, first such component as (L, R) Fractions or None, number of isolated
    lonely points)."""
    Lc = reduce(lcm, Ks)
    S = 8 * Lc                       # t = x / S
    iv = []
    for K in set(Ks):
        c = Lc // K
        for j in range(0, K + 1):
            iv.append(((8 * j - 1) * c, (8 * j + 1) * c))
    iv.sort()
    npos = 0; first = None; npts = 0
    cur_r = iv[0][1]
    for lo, hi in iv[1:]:
        if lo > cur_r:
            npos += 1
            if first is None: first = (F(cur_r, S), F(lo, S))
        elif lo == cur_r:
            npts += 1
        if hi > cur_r: cur_r = hi
    return npos, first, npts


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    pops = ('all', 'real')
    tot = Counter(); Wn = Counter()
    errE1 = errE2 = errE3 = 0
    pat = {p: Counter() for p in pops}            # per clear u of a W member: (n_left, n_right)
    side = {p: Counter() for p in pops}           # per clear u: 'right'/'left'/'point'
    memb = {p: Counter() for p in pops}           # per member: 'has_positive'/'all_points'
    byk = {p: Counter() for p in pops}            # (k, member class)
    minw = {p: None for p in pops}; maxw = {p: None for p in pops}
    ex_one = {p: [] for p in pops}; ex_pt = {p: [] for p in pops}
    # k = 0 structural law: W iff C meets both pairs {1,7},{3,5}; all-points iff C = {1,3,5,7}
    k0law_bad = 0
    errLand = [0]                                 # landing is not the left end of its full component
    # all-points law (any k): every clear u has {u mod 8, -u mod 8} subset of C
    q3 = {p: Counter() for p in pops}
    q3_land = {p: Counter() for p in pops}
    q3_none = {p: [] for p in pops}; q3_ex = {p: {} for p in pops}
    q3_Cset = {p: Counter() for p in pops}
    q3_kstrict = {p: Counter() for p in pops}
    for Ks in combinations_with_replacement(range(1, N + 1), 7):
        if reduce(gcd, Ks) != 1: continue
        real = all(Ks.count(x) <= 2 for x in set(Ks))
        P = ('all', 'real') if real else ('all',)
        for p in P: tot[p] += 1
        vs = [nu2(K) for K in Ks]; v = max(vs); k = max(0, v - 2)
        D = 2 ** k; M = 8 * D
        clear = []; anystrict = False
        for u in range(1, M, 2):
            rs = [(u * K) % M for K in Ks]
            if all(D <= r <= 7 * D for r in rs):
                clear.append((u, rs))
                if all(D < r < 7 * D for r in rs):
                    anystrict = True; break
        if not clear or anystrict:
            if k == 0:
                C = {(K >> k) % 8 for K, x in zip(Ks, vs) if x == k}
                predW = bool(C & {1, 7}) and bool(C & {3, 5})
                if predW: k0law_bad += 1
            continue
        for p in P: Wn[p] += 1
        C = {(K >> k) % 8 for K, x in zip(Ks, vs) if x == k}
        has_pos = False
        for u, rs in clear:
            left = [K for K, r in zip(Ks, rs) if r == D]
            right = [K for K, r in zip(Ks, rs) if r == 7 * D]
            if any(nu2(K) != k for K in left + right): errE1 += 1
            pl = [K for K, x in zip(Ks, vs) if x == k and (K >> k) % 8 == u % 8]
            pr = [K for K, x in zip(Ks, vs) if x == k and (K >> k) % 8 == (-u) % 8]
            if sorted(pl) != sorted(left) or sorted(pr) != sorted(right): errE2 += 1
            L, U = component(Ks, u, M); t = F(u, M)
            assert L <= t <= U
            w = U - L
            if left and right: s = 'point'; ok = (w == 0)
            elif left: s = 'right'; ok = (L == t and U > t)
            else: s = 'left'; ok = (U == t and L < t)
            if not ok: errE3 += 1
            for p in P:
                pat[p][(len(left), len(right))] += 1
                side[p][s] += 1
                if w > 0:
                    if minw[p] is None or w < minw[p][0]: minw[p] = (w, Ks, u, L, U)
                    if maxw[p] is None or w > maxw[p][0]: maxw[p] = (w, Ks, u, L, U)
                    if len(ex_one[p]) < 4 and (not ex_one[p] or ex_one[p][-1][0] != Ks):
                        ex_one[p].append((Ks, f"u/M={u}/{M}", s, f"[{L}, {U}]", f"width {w}"))
            if w > 0: has_pos = True
        cls = 'has_positive' if has_pos else 'all_points'
        allpt_pred = all({u % 8, (-u) % 8} <= C for u, _ in clear)
        if allpt_pred != (not has_pos): errE3 += 1
        if k == 0:
            predW = bool(C & {1, 7}) and bool(C & {3, 5})
            if not predW or (C == {1, 3, 5, 7}) != (not has_pos): k0law_bad += 1
        for p in P:
            memb[p][cls] += 1; byk[p][(k, cls)] += 1
        if has_pos: continue
        # Q3 on all-point members
        s1 = strict_D(Ks, 2 * D); s2 = strict_D(Ks, 4 * D)
        npos, first, npts = global_sweep(Ks)
        a, b, ch = cascade(Ks)
        Ll, Ul = interval(Ks, a, b); land = F(a, b); lw = F(*Ul) - F(*Ll)
        Lf, Uf = component(Ks, a, b)
        if Lf != land or Uf - Lf != lw: errLand[0] += 1
        key = (s1 is not None, s2 is not None, npos > 0, lw > 0)
        for p in P:
            if len(ex_pt[p]) < 4: ex_pt[p].append((Ks, [f"{u}/{M}" for u, _ in clear]))
            q3[p][key] += 1
            q3_land[p][(land == F(1, 8 * min(Ks)), lw > 0)] += 1
            q3_Cset[p][(k, tuple(sorted(C)))] += 1
            q3_kstrict[p][(k, s1 is not None, s2 is not None)] += 1
            if key not in q3_ex[p]:
                q3_ex[p][key] = (Ks, f"k={k}", f"strict k+1: {s1}", f"strict k+2: {s2}",
                                 f"first positive component {None if first is None else (str(first[0]), str(first[1]))}",
                                 f"landing {land} after {ch} moves, component width {lw}")
            if npos == 0 and len(q3_none[p]) < 12:
                q3_none[p].append((Ks, f"isolated lonely points in [0,1]: {npts}", f"landing {land}"))
    print(f"N={N}")
    print(f"cross-checks: E1 (edge reading valuation != k) {errE1}; E2 (edge set != odd-part class rule) {errE2};"
          f" E3 (width/side rule or all-point law fails) {errE3}; k=0 law failures {k0law_bad};"
          f" landing not the left end of its component {errLand[0]}")
    for p in pops:
        print(f"== population {p}: primitive multisets {tot[p]}; W members {Wn[p]}")
        print(f"  Q1 per clear u: (n_left_edge, n_right_edge) {dict(sorted(pat[p].items()))}")
        print(f"  Q1 per clear u: component side {dict(side[p])}  (right = [u/M, R], left = [L, u/M], point = {{u/M}})")
        if minw[p]:
            w, Ks, u, L, U = minw[p]; print(f"  Q1 least positive width {w} at {Ks} u={u}: [{L}, {U}]")
            w, Ks, u, L, U = maxw[p]; print(f"  Q1 largest width {w} at {Ks} u={u}: [{L}, {U}]")
        print(f"  Q1 examples one-sided: {ex_one[p]}")
        print(f"  Q2 members: {dict(memb[p])}; by (k, class): {dict(sorted(byk[p].items()))}")
        print(f"  Q2 examples all-points members (clear u/M): {ex_pt[p]}")
        print(f"  Q3 all-point members by (strict k+1, strict k+2, positive component in (0,1], landing width>0): {dict(sorted(q3[p].items()))}")
        print(f"  Q3 by (k, strict k+1, strict k+2): {dict(sorted(q3_kstrict[p].items()))}")
        print(f"  Q3 by (landing = 1/(8 min K), landing width>0): {dict(sorted(q3_land[p].items()))}")
        print(f"  Q3 by (k, C = odd-part classes mod 8 of valuation-k readings): {dict(sorted(q3_Cset[p].items()))}")
        for key, e in sorted(q3_ex[p].items()):
            print(f"  Q3 example {key}: {e}")
        print(f"  Q3 members with NO positive-width lonely component in (0,1] (first 12): {q3_none[p]}")


if __name__ == '__main__':
    main()
