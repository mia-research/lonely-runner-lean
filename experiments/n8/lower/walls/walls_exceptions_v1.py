"""Rule-10 study of the classes left by Q1-Q3 of Brief A (walls of the top-scale dyadic witness).
Population: W members whose every clear top-scale odd numerator u/M is an isolated point of the lonely set
("all-point members"), primitive multisets of seven readings in 1..N (all; realisable = each value at most twice).

(a) All-point members with NO positive-width lonely component in (0,1]: the exact lonely set of [0,1]
    (a finite set of points), whether it equals the clear top-scale instants, and the inclusion-minimal
    sub-multisets S whose own lonely set in (0,1) has no positive-width component (the readings that force it).
(b) All-point members whose cascade landing (from 1/(8 min K), reused `cascade`) is a width-0 component:
    is the landing one of the clear top-scale instants u/M, the number of moves, min K, and k.
Exact integers / Fraction only. Usage: python3 walls_exceptions_v1.py N
"""
import sys, os
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from math import gcd, lcm
from functools import reduce
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..'))); sys.path.insert(0, HERE)
from low_component_census_v1 import nu2, cascade          # paid reuse (read only)
from walls_census_v2 import component                     # full component (this directory)


def lonely_structure(Ks):
    """Exact lonely set of [0,1] for readings Ks: (list of positive-width components, list of isolated points)."""
    Ks = sorted(set(Ks)); Lc = reduce(lcm, Ks); S = 8 * Lc
    iv = sorted(((8 * j - 1) * (Lc // K), (8 * j + 1) * (Lc // K)) for K in Ks for j in range(K + 1))
    comps = []; pts = []; cur = iv[0][1]
    for lo, hi in iv[1:]:
        if lo > cur: comps.append((F(cur, S), F(lo, S)))
        elif lo == cur: pts.append(F(cur, S))
        if hi > cur: cur = hi
    return comps, pts


def cover_chain(Ks, a, b):
    """Exact chain of blocked open windows ((8j-1)/(8K),(8j+1)/(8K)) covering the open gap (a, b) between two
    consecutive lonely points: greedy, each step the window reaching furthest right among those containing the
    current point (or starting at it, when the current point is a lonely point). Returns [(K, j)]."""
    cur = a; chain = []
    while cur < b:
        best = None
        for K in set(Ks):
            j = (8 * K * cur + 1) // 8          # candidate window index with left end <= cur
            for jj in (j - 1, j, j + 1):
                lo = F(8 * jj - 1, 8 * K); hi = F(8 * jj + 1, 8 * K)
                if lo <= cur < hi and (lo < cur or cur == a):
                    if best is None or hi > best[2]: best = (K, jj, hi)
        if best is None: return None
        chain.append((best[0], best[1])); cur = best[2]
    return chain


def dyadic_form(t):
    """t = u / 2^(j+3), u odd, j >= 0 -> (u, j); else None."""
    d = t.denominator
    if d & (d - 1) or d < 8: return None
    return t.numerator, d.bit_length() - 1 - 3


def classify(Ks):
    vs = [nu2(K) for K in Ks]; k = max(0, max(vs) - 2); D = 2 ** k; M = 8 * D
    clear = []
    for u in range(1, M, 2):
        rs = [(u * K) % M for K in Ks]
        if all(D <= r <= 7 * D for r in rs):
            if all(D < r < 7 * D for r in rs): return None
            clear.append(u)
    if not clear: return None
    C = {(K >> k) % 8 for K, x in zip(Ks, vs) if x == k}
    if not all({u % 8, (-u) % 8} <= C for u in clear): return None   # [P] all-point law (E3 cross-checked)
    return k, M, clear, C


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    noPos = []; landB = Counter(); landEx = {}; dyd = Counter(); dydEx = {}; gen = Counter(); genEx = {}
    for Ks in combinations_with_replacement(range(1, N + 1), 7):
        if reduce(gcd, Ks) != 1: continue
        c = classify(Ks)
        if c is None: continue
        k, M, clear, C = c
        real = all(Ks.count(x) <= 2 for x in set(Ks))
        comps, pts = lonely_structure(Ks)
        if not comps:
            noPos.append((Ks, real, k, M, clear, pts))
        a, b, ch = cascade(Ks); land = F(a, b)
        L, U = component(Ks, a, b)
        if U == L:
            at_top = any(land == F(u, M) for u in clear)
            # general wall rule [P]: t = u/(8R) in lowest terms (u odd); K at left edge iff K = R*o, o = u mod 8;
            # at right edge iff K = R*o, o = -u mod 8. Check on every width-0 landing.
            dd = land.denominator; uu0 = land.numerator
            if dd % 8: gen['denominator not 8R'] += 1
            else:
                R = dd // 8
                lft = [K for K in Ks if (K * land - F(1, 8)).denominator == 1]
                rgt = [K for K in Ks if (K * land - F(7, 8)).denominator == 1]
                pl = [K for K in Ks if K % R == 0 and (K // R) % 8 == uu0 % 8]
                pr = [K for K in Ks if K % R == 0 and (K // R) % 8 == (-uu0) % 8]
                okg = bool(lft) and bool(rgt) and sorted(lft) == sorted(pl) and sorted(rgt) == sorted(pr)
                Rkey = 'R = 2^j' if R & (R - 1) == 0 else f'R odd part {R >> nu2(R)}'
                gen[(Rkey, okg)] += 1; genEx.setdefault((Rkey, okg), (Ks, str(land), lft, rgt))
            df = dyadic_form(land)
            if df is None: dyd['non-dyadic'] += 1; dydEx.setdefault('non-dyadic', (Ks, str(land)))
            else:
                uu, j = df; D = 2 ** j; Mj = 8 * D
                rs = [(uu * K) % Mj for K in Ks]
                lft = [K for K, r in zip(Ks, rs) if r == D]; rgt = [K for K, r in zip(Ks, rs) if r == 7 * D]
                ok = (lft and rgt and all(nu2(K) == j for K in lft + rgt)
                      and all((K >> j) % 8 == uu % 8 for K in lft) and all((K >> j) % 8 == (-uu) % 8 for K in rgt))
                dyd[(j - k, bool(ok))] += 1; dydEx.setdefault((j - k, bool(ok)), (Ks, str(land), lft, rgt))
            key = (real, k, ch == 0, at_top, min(Ks))
            landB[key] += 1
            if (k, ch == 0, at_top) not in landEx: landEx[(k, ch == 0, at_top)] = (Ks, f"landing {land}", f"moves {ch}")
    print(f"N={N}")
    print(f"(a) all-point members with no positive-width lonely component in (0,1]: {len(noPos)}"
          f" (realisable {sum(1 for x in noPos if x[1])})")
    for Ks, real, k, M, clear, pts in noPos:
        top = [F(u, M) for u in clear]
        inner = [p for p in pts if 0 < p < 1]
        # inclusion-minimal sub-multisets (as index subsets) with no positive-width lonely component in (0,1)
        forcing = []
        for r in range(1, 8):
            for idx in combinations(range(7), r):
                S = tuple(Ks[i] for i in idx)
                if any(set(idx) >= set(f) for f, _ in forcing): continue
                comps, spts = lonely_structure(S)
                if not comps: forcing.append((idx, S))
        fz = sorted({S for _, S in forcing})
        ch = []
        ends = [F(0)] + sorted(p for p in inner if p <= F(1, 2)) + [F(1, 2)]
        for x, y in zip(ends, ends[1:]):
            ch.append((str(x), str(y), cover_chain(Ks, x, y)))
        print(f"  {Ks} realisable={real} k={k}: lonely set in (0,1) = {[str(p) for p in inner]};"
              f" equals clear top-scale instants: {sorted(inner) == sorted(top)}; minimal forcing sub-multisets: {fz}")
        print(f"      covering chains (K, j) of the gaps in (0, 1/2] (the rest by t -> 1-t): {ch}")
        for S in fz:
            comps, spts = lonely_structure(S)
            print(f"      sub-multiset {S}: lonely set in (0,1) = {[str(p) for p in spts if 0 < p < 1]}")
    print(f"(b) all-point members whose cascade landing is a width-0 component, by"
          f" (realisable, k, zero moves, landing is a clear top-scale u/M, min K):")
    for key, n in sorted(landB.items()):
        print(f"  {key}: {n}")
    print(f"  examples by (k, zero moves, landing at top scale): {landEx}")
    print(f"(b') width-0 landings: dyadic form u/2^(j+3), by (j - k, both edges held by valuation-j readings with odd"
          f" parts = u, -u mod 8), or non-dyadic: {dict(dyd)}")
    print(f"  examples: {dydEx}")
    print(f"(b'') width-0 landings, general wall rule (t = u/(8R) lowest terms; edges = readings R*o with o = u / -u mod 8,"
          f" both present), by (R type, rule holds): {dict(gen)}")
    print(f"  examples: {genEx}")


if __name__ == '__main__':
    main()
