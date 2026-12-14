"""Test (E1098; finer time grid i/240): does the two-time separation lemma of the incoming order-six note carry the order-eight
near-collision pair members, replacing the four-variable two-phase certificate (two_phase_cert_v2)?
Lemma (by hand): if the third reading y blocks both u and v (circDist(wy + y u), circDist(wy + y v) < 1/8),
then circDist(y (v - u)) < 1/4.  So two core-clear times with circDist(y (v - u)) >= 1/4 leave one time
clear of all six readings, for EVERY third phase wy.
Statement tested, per case: for all w in [0,1], c in the case range and y in the case's y range, there is a
pair u < v of grid times in [0, 2] (the pair may depend on y), both clearing the five core readings
w + (k + c)u, with {y (v - u)} in [1/4, 3/4].  Checked as: the union over all pairs of robust times of the
closed y-intervals covers the y range.  Core phases are affine in (w, c): a time is accepted on
a rectangle only if all 4 corners of all five phases lie in one band [m + 1/8, m + 7/8].  Exact Fractions."""
from fractions import Fraction as F
from math import floor
R = F(1, 8); Q = F(1, 4)
U = [F(i, 240) for i in range(481)]
CASES = {"L0P": (2, (-Q, F(0)), (F(1), F(9, 4))), "L0Q": (2, (F(0), Q), (F(3, 4), F(2))),
         "L1P": (3, (-Q, F(0)), (F(3, 4), F(2))), "L1Q": (3, (F(0), Q), (F(1), F(9, 4)))}
def robust(k0, w0, w1, c0, c1):
    out = []
    for u in U:
        ok = True
        for k in range(k0, k0 + 5):
            vals = [w + (k + c) * u for w in (w0, w1) for c in (c0, c1)]
            lo, hi = min(vals), max(vals); m = floor(lo)
            if not (lo >= m + R and hi <= m + 1 - R): ok = False; break
        if ok: out.append(u)
    return out
def covers(S, lo, hi):
    iv = []
    for i, u in enumerate(S):
        for v in S[i + 1:]:
            g = v - u
            for m in range(0, int(hi * g) + 1):
                a, b = max(lo, (m + Q) / g), min(hi, (m + 1 - Q) / g)
                if a <= b: iv.append((a, b))
    fr = lo
    for a, b in sorted(iv):
        if a > fr: return False
        fr = max(fr, b)
        if fr >= hi: return True
    return fr >= hi
stats = {}
def prove(case, k0, w0, w1, c0, c1, yr, d):
    st = stats[case]; st[0] += 1
    if covers(robust(k0, w0, w1, c0, c1), *yr): st[1] += 1; st[2] = max(st[2], d); return
    if d >= 12: st[3] += 1; return
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; prove(case, k0, w0, m, c0, c1, yr, d + 1); prove(case, k0, m, w1, c0, c1, yr, d + 1)
    else:
        m = (c0 + c1) / 2; prove(case, k0, w0, w1, c0, m, yr, d + 1); prove(case, k0, w0, w1, m, c1, yr, d + 1)
for case, (k0, cr, yr) in CASES.items():
    stats[case] = [0, 0, 0, 0]
    prove(case, k0, F(0), F(1), cr[0], cr[1], yr, 0)
    print(case, "nodes", stats[case][0], "leaves", stats[case][1], "max depth", stats[case][2], "UNCOVERED", stats[case][3], flush=True)
