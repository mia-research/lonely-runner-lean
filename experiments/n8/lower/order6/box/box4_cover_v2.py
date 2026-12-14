"""E1101: exact cover of the order-eight four-coordinate box, v2 (shared by box4_cell_cert_v2 and box4_lean_gen_v1).
Speeds (1,2,3,4,5+d0,6+d1,7+d2,8+d3), 0 <= d_i <= 1.  A region is a box; a leaf closes it by
  ('near', c, pair)                 the subject is in `pair`, whose gap is <= 1/4 on the whole box (near_pair4 + kPhase);
  ('time', c, w, ms)                one time t = (j+s)/r_i, every other reading clear on the whole box;
  ('cut',  c, f, PA, PB)            the box is cut by the affine plane f = 0; payload PA closes {f >= 0}, PB closes
                                    {f <= 0}; a payload is ('time', w, ms) or ('near', pair).
Changes from v1 (box4_cover_v1, kept as a record): candidate times are ranked by the box they cover; a time is checked
exactly on a box by min over the box of an affine form = f(centre) - sum |g_i| h_i; splits are binary on the longest
side; a box crossing a pair's gap plane (gap = 1/4) may be cut along it with `near` on the small-gap side.
The time-cut exists because at the AP corner two anchored times split the corner along a plane through the corner
(subject 7: t near 1/8 and 7/8 split along 7 d2 = 6 d3, t near 3/8 and 5/8 along 5 d0 = 2 d3; box4_corner_v1.out).  All checks exact (Fraction); floats only
rank candidates."""
from fractions import Fraction as F
from math import floor
from itertools import product
n = 8; D = 4; R = F(1, 8); G = F(1, 4); TMAX = 16; MAXD = 30; TOP = 40
V = [(F(i + 1), (F(0),) * D) for i in range(n - D)] + \
    [(F(n - D + 1 + q), tuple(F(1) if r == q else F(0) for r in range(D))) for q in range(D)]
def ev(a, x): return a[0] + sum(c * xi for c, xi in zip(a[1], x))
def lin(p, a, q, b): return (p * a[0] + q * b[0], tuple(p * u + q * v for u, v in zip(a[1], b[1])))
def rd(k, o):
    s = 1 if o > k else -1
    return (s * (V[o][0] - V[k][0]), tuple(s * (a - b) for a, b in zip(V[o][1], V[k][1])))
def verts(c): return list(product(*[(lo, hi) for lo, hi in c]))
def cen(c): return tuple((lo + hi) / 2 for lo, hi in c)
def boxmin(f, c):
    x0 = cen(c); return ev(f, x0) - sum(abs(g) * (hi - lo) / 2 for g, (lo, hi) in zip(f[1], c))
def boxmax(f, c):
    x0 = cen(c); return ev(f, x0) + sum(abs(g) * (hi - lo) / 2 for g, (lo, hi) in zip(f[1], c))
def side_verts(c, f, sgn):
    vs = verts(c); out = [v for v in vs if sgn * ev(f, v) >= 0]
    for a in vs:
        for b in vs:
            if a < b and sum(x != y for x, y in zip(a, b)) == 1:
                fa, fb = ev(f, a), ev(f, b)
                if fa * fb < 0:
                    lam = fa / (fa - fb); out.append(tuple(x + lam * (y - x) for x, y in zip(a, b)))
    return out
pairs = [(4, 5), (5, 6), (6, 7)]
def gapf(p, q): return lin(1, rd(p, q), -1, (G, (F(0),) * D))     # gap - 1/4
def forms(k, w, x0):
    oi, j, s = w; q = j + s; ri = rd(k, oi)
    if ev(ri, x0) <= 0: return None
    t = q / ev(ri, x0); ms = {}; fs = [(ri, None)]
    for o in range(n):
        if o in (k, oi): continue
        r = rd(k, o); m = floor(ev(r, x0) * t); ms[o] = m
        fs.append((lin(q, r, -(m + R), ri), o)); fs.append((lin(m + 1 - R, ri, -q, r), o))
    ms[oi] = j
    return ms, fs
def ok_box(fs, c): return all(boxmin(f, c) > 0 if o is None else boxmin(f, c) >= 0 for f, o in fs)
def ok_pts(fs, pts): return all(ev(f, p) > 0 if o is None else ev(f, p) >= 0 for f, o in fs for p in pts)
def ranked(k, c, x0=None):
    """Candidate times ranked (float) by worst normalised slack on the box c, measured at x0 (default centre)."""
    x0 = tuple(map(float, x0 if x0 is not None else cen(c))); h = [float(hi - lo) / 2 for lo, hi in c]
    RD = {o: (float(rd(k, o)[0]), [float(a) for a in rd(k, o)[1]]) for o in range(n) if o != k}
    rc = {o: RD[o][0] + sum(a * b for a, b in zip(RD[o][1], x0)) for o in RD}
    out = []
    for oi, ri in rc.items():
        if ri <= 1e-9: continue
        for j in range(0, int(TMAX * ri) + 1):
            for s in (0.125, 0.875):
                q = j + s; t = q / ri; worst = 1e9
                for o in rc:
                    if o == oi: continue
                    y = rc[o] * t; m = floor(y)
                    for cr, cq in ((1, -(m + 0.125)), (-1, m + 0.875)):
                        val = cr * q * rc[o] + cq * ri
                        g = sum(abs(cr * q * a + cq * b) * hh for a, b, hh in zip(RD[o][1], RD[oi][1], h))
                        worst = min(worst, (val - g) / ri)
                out.append((worst, (oi, j, F(s).limit_denominator(8))))
    out.sort(key=lambda x: -x[0]); return out
def try_time(k, c):
    for sc, w in ranked(k, c)[:TOP]:
        r = forms(k, w, cen(c))
        if r and ok_box(r[1], c): return ('time', w, r[0])
    return None
def try_time_pts(k, c, pts):
    xB = tuple(sum(p[i] for p in pts) / len(pts) for i in range(D))
    for sc, w in ranked(k, c, xB)[:TOP]:
        r = forms(k, w, xB)
        if r and ok_pts(r[1], pts): return ('time', w, r[0])
    return None
def build(k, c, depth):
    for p, q in pairs:
        if k in (p, q) and boxmax(gapf(p, q), c) <= 0: return ('near', c, (p, q))
    tm = try_time(k, c)
    if tm: return ('time', c, tm[1], tm[2])
    for p, q in pairs:                                   # near-cut along the gap plane
        if k in (p, q) and boxmin(gapf(p, q), c) < 0 < boxmax(gapf(p, q), c):
            f = gapf(p, q); pts = side_verts(c, f, 1)
            tA = try_time_pts(k, c, pts)
            if tA: return ('cut', c, f, tA, ('near', (p, q)))
    for sc, w in ranked(k, c)[:TOP]:                     # time-cut: one failing form
        r = forms(k, w, cen(c))
        if not r: continue
        bad = [(f, o) for f, o in r[1] if (boxmin(f, c) <= 0 if o is None else boxmin(f, c) < 0)]
        if len(bad) != 1 or bad[0][1] is None: continue
        f = bad[0][0]; pB = side_verts(c, f, -1)
        if not pB: continue
        tB = try_time_pts(k, c, pB)
        if tB:
            assert ok_pts(r[1], side_verts(c, f, 1))
            return ('cut', c, f, ('time', w, r[0]), tB)
    assert depth < MAXD, (k, c)
    i = max(range(D), key=lambda q: (c[q][1] - c[q][0], -((q + depth) % D)))
    m = (c[i][0] + c[i][1]) / 2
    lo = list(c); hi = list(c); lo[i] = (c[i][0], m); hi[i] = (m, c[i][1])
    return ('split', c, (i, m), [build(k, lo, depth + 1), build(k, hi, depth + 1)])
