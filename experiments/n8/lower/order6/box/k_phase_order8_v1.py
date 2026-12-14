"""k-phase test (E1099), order eight, FOUR displaced coordinates: V = (1, 2, 3, 4, 5+d0, 6+d1, 7+d2, 8+d3), d in [0,1].
A near-collision pair member X at ghost s in {6, 7, 8}, pair gap gamma <= 1/4, has four core readings k + c
(k = s-4 .. s-1; c = -a <= 0 for the slower member P, c = b >= 0 for the faster Q, |c| <= 1/4) and TWO extra
readings y1, y2 (the other two displaced runners), with independent phases wy1, wy2.

Counting lemma (by hand).  Reading y blocks time t iff circDist(wy + y t) < 1/8, i.e. y t lies in an open arc
of length 1/4 (mod 1).  For a finite candidate set C of core-clear times and y in an interval [y0, y1], the
number of candidates y can block is at most
    B(C, [y0, y1]) = max over s of #{t in C : the phase arc [y0 t, y1 t] meets the open arc (s, s + 1/4)}.
If B(C, Y1) + B(C, Y2) < |C| for the y1-interval Y1 and y2-interval Y2, then for every wy1, wy2 some t in C
is blocked by neither, so all six readings are clear at t.  The two extra readings decouple: B for y1 depends
only on Y1, B for y2 only on Y2.

Statement tested, per case: for all w in [0,1], c in the case range, y1 in R1, y2 in R2 there is such a t on
the grid i/240 in [0, 2].  Checked as: on each (w, c) rectangle, C = grid times at which all four core phases
w + (k + c)t lie in one band [m + 1/8, m + 7/8] at all 4 corners (affine in (w, c)); each y range is cut into
pieces; need max_piece B(C, piece of R1) + max_piece B(C, piece of R2) < |C|.  Exact Fractions.
The y ranges are over-approximations over the case's X range (c and y are not coupled)."""
from fractions import Fraction as F
from math import floor
import sys
R = F(1, 8); Q = F(1, 4); NT = int(sys.argv[1]) if len(sys.argv) > 1 else 240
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
def maxB(C, lo, hi, pieces):
    return max(B(C, lo + (hi - lo) * i / pieces, lo + (hi - lo) * (i + 1) / pieces) for i in range(pieces))
stats = {}
def prove(case, k0, w0, w1, c0, c1, R1, R2, d):
    st = stats[case]; st[0] += 1
    C = robust(k0, w0, w1, c0, c1)
    if C:
        for pieces in (16, 64):
            if maxB(C, *R1, pieces) + maxB(C, *R2, pieces) < len(C):
                st[1] += 1; st[2] = max(st[2], d); st[4] = min(st[4], len(C)); return
    if d >= 10: st[3] += 1; st[5].append((w0, w1, c0, c1, len(C))); return
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; prove(case, k0, w0, m, c0, c1, R1, R2, d + 1); prove(case, k0, m, w1, c0, c1, R1, R2, d + 1)
    else:
        m = (c0 + c1) / 2; prove(case, k0, w0, w1, c0, m, R1, R2, d + 1); prove(case, k0, w0, w1, m, c1, R1, R2, d + 1)
for case, (k0, cr, R1, R2) in CASES.items():
    stats[case] = [0, 0, 0, 0, 10**9, []]
    prove(case, k0, F(0), F(1), cr[0], cr[1], R1, R2, 0)
    s = stats[case]
    print(case, "grid i/%d" % NT, "nodes", s[0], "leaves", s[1], "max depth", s[2], "min |C| at a leaf", s[4], "UNCOVERED", s[3], flush=True)
    for b in s[5][:5]: print("   uncovered rectangle w [%s, %s] c [%s, %s] |C| = %d" % b)
