"""k-phase test (E1099), version 2: exact two-arc cover test in place of counting.
Box, cases and candidate sets as in k_phase_order8_v1 (four displaced coordinates; near-pair member X with four
core readings k + c and two extra readings y1, y2 with independent phases wy1, wy2).

Lemma (by hand).  Reading y blocks time t iff y t lies in an open arc (s, s + 1/4) mod 1 (s = -wy - 1/8).
For y in an interval [y0, y1] the candidates y can block with window start s lie in
    M(s) = {t in C : the phase arc [y0 t, y1 t] meets (s, s + 1/4)}.
Every M(s) is contained in M(s') for s' just to the right of some arc start (the sets only grow at starts),
so the family F of these finitely many sets contains a superset of every blockable set.
If for every piece P1 of R1, piece P2 of R2, M1 in F(P1), M2 in F(P2): M1 u M2 != C, then for every
y1 in R1, y2 in R2, wy1, wy2 some t in C is blocked by neither reading: all six readings are clear at t.
Pieces are independent (y1, y2 independent), so the check runs over the union of the families.

Statement tested, per case: for all w in [0,1], c in the case range, y1 in R1, y2 in R2, wy1, wy2 in [0,1],
some grid time t = i/NT in [0, 2] clears the four core readings and both extra readings.  Exact Fractions."""
from fractions import Fraction as F
from math import floor
import sys
R = F(1, 8); Q = F(1, 4); NT = int(sys.argv[1]) if len(sys.argv) > 1 else 240
ONLY = sys.argv[2] if len(sys.argv) > 2 else None; MAXD = int(sys.argv[3]) if len(sys.argv) > 3 else 10
U = [F(i, NT) for i in range(2 * NT + 1)]
CASES = {  # name: (k0, c range, R1, R2)
    "G6P": (2, (-Q, F(0)), (F(1), F(9, 4)), (F(2), F(13, 4))),     # Y1 = 7+d2, Y2 = 8+d3
    "G6Q": (2, (F(0), Q), (F(3, 4), F(2)), (F(7, 4), F(3))),
    "G7P": (3, (-Q, F(0)), (F(3, 4), F(2)), (F(1), F(9, 4))),      # Y1 = 5+d0, Y2 = 8+d3
    "G7Q": (3, (F(0), Q), (F(1), F(9, 4)), (F(3, 4), F(2))),
    "G8P": (4, (-Q, F(0)), (F(7, 4), F(3)), (F(3, 4), F(2))),      # Y1 = 5+d0, Y2 = 6+d1
    "G8Q": (4, (F(0), Q), (F(2), F(13, 4)), (F(1), F(9, 4))),
}
def robust(k0, w0, w1, c0, c1):
    out = []
    for u in U:
        ok = True
        for k in range(k0, k0 + 4):
            vals = [w + (k + c) * u for w in (w0, w1) for c in (c0, c1)]
            lo, hi = min(vals), max(vals); m = floor(lo)
            if not (lo >= m + R and hi <= m + 1 - R): ok = False; break
        if ok: out.append(u)
    return out
def B(C, y0, y1):
    # candidate t is counted for window start s iff s in the open arc (y0 t - 1/4, y1 t) mod 1
    arcs = []
    for t in C:
        a, b = y0 * t - Q, y1 * t
        if b - a >= 1: arcs.append(None)            # meets every window
        else: arcs.append((a - floor(a), b - a))  # start in [0,1), length < 1
    full = sum(1 for x in arcs if x is None); rest = [x for x in arcs if x is not None]
    best = 0
    for (x, _) in rest:                              # the max overlap of open arcs is attained just right of a start
        cnt = sum(1 for (a, L) in rest if ((x - a) - floor(x - a)) < L)
        best = max(best, cnt)
    return full + best
def family(C, lo, hi, pieces):
    fam = set()
    for p in range(pieces):
        y0 = lo + (hi - lo) * p / pieces; y1 = lo + (hi - lo) * (p + 1) / pieces
        arcs = []
        for t in C:
            a, b = y0 * t - Q, y1 * t
            arcs.append(None if b - a >= 1 else (a - floor(a), b - a))
        always = sum(1 << i for i, x in enumerate(arcs) if x is None)
        for x in arcs:
            if x is None: continue
            m = always
            for i, z in enumerate(arcs):
                if z is not None and ((x[0] - z[0]) - floor(x[0] - z[0])) < z[1]: m |= 1 << i
            fam.add(m)
        if not any(x is not None for x in arcs): fam.add(always)
    fam = sorted(fam, key=lambda m: -bin(m).count("1"))
    keep = []
    for m in fam:
        if not any((m | k) == k for k in keep): keep.append(m)
    return keep
def two_arc_safe(C, R1, R2, pieces):
    full = (1 << len(C)) - 1
    F1 = family(C, *R1, pieces); F2 = family(C, *R2, pieces)
    for m1 in F1:
        need = full & ~m1
        if any((need & ~m2) == 0 for m2 in F2): return False
    return True
stats = {}
def prove(case, k0, w0, w1, c0, c1, R1, R2, d):
    st = stats[case]; st[0] += 1
    C = robust(k0, w0, w1, c0, c1)
    if C:
        for pieces in (16, 64):
            if two_arc_safe(C, R1, R2, pieces):
                st[1] += 1; st[2] = max(st[2], d); st[4] = min(st[4], len(C)); return
    if d >= MAXD: st[3] += 1; st[5].append((w0, w1, c0, c1, len(C))); return
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; prove(case, k0, w0, m, c0, c1, R1, R2, d + 1); prove(case, k0, m, w1, c0, c1, R1, R2, d + 1)
    else:
        m = (c0 + c1) / 2; prove(case, k0, w0, w1, c0, m, R1, R2, d + 1); prove(case, k0, w0, w1, m, c1, R1, R2, d + 1)
for case, (k0, cr, R1, R2) in CASES.items():
    if ONLY and case != ONLY: continue
    stats[case] = [0, 0, 0, 0, 10**9, []]
    prove(case, k0, F(0), F(1), cr[0], cr[1], R1, R2, 0)
    s = stats[case]
    print(case, "grid i/%d" % NT, "nodes", s[0], "leaves", s[1], "max depth", s[2], "min |C| at a leaf", s[4], "UNCOVERED", s[3], flush=True)
    for b in s[5][:5]: print("   uncovered rectangle w [%s, %s] c [%s, %s] |C| = %d" % b)
