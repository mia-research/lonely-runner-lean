"""k-phase test (E1099), version 3: MOVING candidate times.  Cases as in k_phase_order8_v1/v2 (order eight,
four displaced coordinates; near-pair member with four core readings k + c, k = k0..k0+3, and two extra
readings y1, y2 with independent phases wy1, wy2).

Candidates.  tau(k, j, s) = (j + s - w)/(k + c): the time at which core reading k sits at position s of its
band j (s in S_LEVEL).  It moves with (w, c).  For another core reading k',
    (k + c) * [w + (k' + c) tau] = w (k - k') + (k' + c)(j + s)          (the w*c terms cancel)
is AFFINE in (w, c), so "k' clear at tau, in band m" is two affine inequalities, exact at the 4 corners of a
(w, c) rectangle.  0 <= tau <= 2 is affine too.  A candidate enters C on a rectangle only if all four core
readings are clear in a fixed band at all 4 corners.

Extra readings.  On the rectangle tau ranges over [tmin, tmax] (extremes at corners: tau is monotone in w and
in c).  For y in a piece [y0, y1] the phase y tau lies in [y0 tmin, y1 tmax].  Two-arc lemma as in v2: build the
family of maximal sets M(s) = {candidates whose phase arc meets the open arc (s, s + 1/4)}; if no M1 (reading
y1, any piece) together with M2 (reading y2, any piece) covers C, then for every y1, y2, wy1, wy2 in range some
candidate is blocked by neither, and all six readings are clear there.

Statement tested, per case: for all w in [0,1], c in the case range, y1 in R1, y2 in R2, wy1, wy2, some
tau in [0, 2] clears the four core readings and both extra readings.  Exact Fractions.
Version 4 adds the GATE-REACHABLE phase domain (option "gate").  The bridge starts at m = ceil(1/(8 gamma))
with core phase w = fract(c m), and |c| <= gamma (c = -a or b, gamma = a + b).  Then
|c m| < |c| (1/(8 gamma) + 1) <= 1/8 + |c|, so w lies in D = {w <= 1/8 + |c|} u {w >= 7/8 - |c|}.
With "gate", a rectangle with w0 > 1/8 + max|c| and w1 < 7/8 - max|c| (entirely outside D) is skipped.
Usage: python3 k_phase_order8_v4.py CASE [MAXDEPTH] [NODE_LIMIT] [gate]"""
from fractions import Fraction as F
from math import floor, ceil
import sys, time
R = F(1, 8); Q = F(1, 4)
CASES = {
    "G6P": (2, (-Q, F(0)), (F(1), F(9, 4)), (F(2), F(13, 4))),
    "G6Q": (2, (F(0), Q), (F(3, 4), F(2)), (F(7, 4), F(3))),
    "G7P": (3, (-Q, F(0)), (F(3, 4), F(2)), (F(1), F(9, 4))),
    "G7Q": (3, (F(0), Q), (F(1), F(9, 4)), (F(3, 4), F(2))),
    "G8P": (4, (-Q, F(0)), (F(7, 4), F(3)), (F(3, 4), F(2))),
    "G8Q": (4, (F(0), Q), (F(2), F(13, 4)), (F(1), F(9, 4))),
}
LEVELS = [[R, 1 - R], [R, F(3, 8), F(5, 8), 1 - R], [R + F(i, 16) for i in range(13)]]
def candidates(k0, w0, w1, c0, c1, S):
    out = []
    corners = [(w, c) for w in (w0, w1) for c in (c0, c1)]
    for k in range(k0, k0 + 4):
        for s in S:
            jlo = floor(min(w - s for w, c in corners)); jhi = ceil(max(w - s + 2 * (k + c) for w, c in corners))
            for j in range(jlo, jhi + 1):
                taus = [(j + s - w) / (k + c) for w, c in corners]
                if min(taus) < 0 or max(taus) > 2: continue
                ok = True
                for k2 in range(k0, k0 + 4):
                    if k2 == k: continue
                    ph = [w + (k2 + c) * t for (w, c), t in zip(corners, taus)]   # exact: affine after scaling
                    m = floor(min(ph))
                    if not (min(ph) >= m + R and max(ph) <= m + 1 - R): ok = False; break
                if ok: out.append((min(taus), max(taus)))
    return sorted(set(out))
def family(C, lo, hi, pieces):
    fam = set()
    for p in range(pieces):
        y0 = lo + (hi - lo) * p / pieces; y1 = lo + (hi - lo) * (p + 1) / pieces
        arcs = []
        for tmin, tmax in C:
            a, b = y0 * tmin - Q, y1 * tmax
            arcs.append(None if b - a >= 1 else (a - floor(a), b - a))
        always = sum(1 << i for i, x in enumerate(arcs) if x is None)
        fam.add(always)
        for x in arcs:
            if x is None: continue
            m = always
            for i, z in enumerate(arcs):
                if z is not None and ((x[0] - z[0]) - floor(x[0] - z[0])) < z[1]: m |= 1 << i
            fam.add(m)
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
case = sys.argv[1]; MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 16; LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
GATE = len(sys.argv) > 4 and sys.argv[4] == "gate"
k0, cr, R1, R2 = CASES[case]
st = {"skipped": 0, "nodes": 0, "leaves": 0, "depth": 0, "unc": [], "level": [0, 0, 0]}
t0 = time.time()
def prove(w0, w1, c0, c1, d):
    st["nodes"] += 1
    A = max(abs(c0), abs(c1))
    if GATE and w0 > F(1, 8) + A and w1 < F(7, 8) - A: st["skipped"] += 1; return
    if st["nodes"] > LIMIT: st["unc"].append((w0, w1, c0, c1, "limit")); return
    for li, S in enumerate(LEVELS):
        C = candidates(k0, w0, w1, c0, c1, S)
        if C and two_arc_safe(C, R1, R2, 32):
            st["leaves"] += 1; st["depth"] = max(st["depth"], d); st["level"][li] += 1; return
    if d >= MAXD: st["unc"].append((w0, w1, c0, c1, len(C))); return
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; prove(w0, m, c0, c1, d + 1); prove(m, w1, c0, c1, d + 1)
    else:
        m = (c0 + c1) / 2; prove(w0, w1, c0, m, d + 1); prove(w0, w1, m, c1, d + 1)
prove(F(0), F(1), cr[0], cr[1], 0)
print(case, "gate domain" if GATE else "all phases", "skipped (outside D)", st["skipped"], "nodes", st["nodes"], "leaves", st["leaves"], "max depth", st["depth"], "leaves by level", st["level"],
      "UNCOVERED", len(st["unc"]), "time %.0fs" % (time.time() - t0), flush=True)
for b in st["unc"][:8]: print("   uncovered w [%s, %s] c [%s, %s] |C| %s" % b)
