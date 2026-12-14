"""E1101: exact cover of the order-eight four-coordinate box, shared by box4_cell_cert_v1 and box4_lean_gen_v1.
Speeds (1,2,3,4,5+d0,6+d1,7+d2,8+d3), 0 <= d_i <= 1.  Leaf types:
  near : the subject is a member of a pair whose gap is <= 1/4 on the whole cell (closed by near_pair4 + kPhase);
  cell : one explicit time t = (j+s)/r_i (r_i a reading, affine in d), every other reading clear at every vertex;
  cut  : the cell is cut by one affine plane f(d) = 0; on {f >= 0} time wA, on {f <= 0} time wB, each checked at
         every vertex of its polytope (box vertices on that side plus the edge crossings of the plane).
The cut type exists because at the AP corner two anchored times split the corner along a plane through the corner
(subject 7: t near 3/8 needs 5 d0 <= 2 d3, t near 5/8 needs 5 d0 >= 2 d3; also 1/8, 7/8 along 7 d2 = 6 d3), which no box
split separates.  Superseded by box4_cover_v2 (v1 gave about 38,000 leaves for subjects 0-6 and was stopped).
All arithmetic exact (Fraction)."""
from fractions import Fraction as F
from math import floor
from itertools import product
n = 8; D = 4; R = F(1, 8); G = F(1, 4); TMAX = 16; MAXD = 7
V = [(F(i + 1), (F(0),) * D) for i in range(n - D)] + \
    [(F(n - D + 1 + q), tuple(F(1) if r == q else F(0) for r in range(D))) for q in range(D)]
def ev(a, x): return a[0] + sum(c * xi for c, xi in zip(a[1], x))
def lin(p, a, q, b): return (p * a[0] + q * b[0], tuple(p * u + q * v for u, v in zip(a[1], b[1])))
def rd(k, o):
    s = 1 if o > k else -1
    return (s * (V[o][0] - V[k][0]), tuple(s * (a - b) for a, b in zip(V[o][1], V[k][1])))
def verts(c): return list(product(*[(lo, hi) for lo, hi in c]))
def cen(c): return tuple((lo + hi) / 2 for lo, hi in c)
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
def skip(k, c):
    for p, q in pairs:
        if k in (p, q) and max(ev(rd(p, q), x) for x in verts(c)) <= G: return (p, q)
    return None
def forms(k, w, x0):
    """Affine forms (all must be >= 0) for candidate w, integers m from the point x0; None if r_i(x0) <= 0."""
    oi, j, s = w; q = j + s; ri = rd(k, oi)
    if ev(ri, x0) <= 0: return None
    t = q / ev(ri, x0); ms = {}; fs = [(ri, None)]
    for o in range(n):
        if o in (k, oi): continue
        r = rd(k, o); m = floor(ev(r, x0) * t); ms[o] = m
        fs.append((lin(q, r, -(m + R), ri), o)); fs.append((lin(m + 1 - R, ri, -q, r), o))
    ms[oi] = j
    return ms, fs
def holds(fs, pts): return all(ev(f, p) > 0 if o is None else ev(f, p) >= 0 for f, o in fs for p in pts)
def cands(k, x0):
    x0 = tuple(map(float, x0))
    rc = {o: float(rd(k, o)[0]) + sum(float(a) * b for a, b in zip(rd(k, o)[1], x0)) for o in range(n) if o != k}
    out = []
    for oi, ri in rc.items():
        if ri <= 1e-9: continue
        for j in range(0, int(TMAX * ri) + 1):
            for s in (R, 1 - R):
                t = (j + float(s)) / ri
                mg = min(min((rc[o] * t) % 1, 1 - (rc[o] * t) % 1) for o in rc if o != oi)
                out.append((mg, (oi, j, s)))
    out.sort(key=lambda x: -x[0]); return [w for _, w in out]
def try_cell(k, c):
    vs = verts(c); x0 = cen(c)
    cs = cands(k, x0)
    for w in cs[:40]:
        r = forms(k, w, x0)
        if r and holds(r[1], vs): return ('cell', c, w, r[0])
    for w in cs[:40]:
        r = forms(k, w, x0)
        if not r: continue
        bad = [(f, o) for f, o in r[1] if any((ev(f, p) <= 0 if o is None else ev(f, p) < 0) for p in vs)]
        if len(bad) != 1 or bad[0][1] is None: continue
        f = bad[0][0]; pB = side_verts(c, f, -1)
        if not pB: continue
        xB = tuple(sum(p[i] for p in pB) / len(pB) for i in range(D))
        for w2 in cands(k, xB)[:60]:
            r2 = forms(k, w2, xB)
            if r2 and holds(r2[1], pB):
                pA = side_verts(c, f, 1)
                assert holds([x for x in r[1] if x[0] is not f], vs) and holds(r[1], pA)
                return ('cut', c, f, (w, r[0]), (w2, r2[0]))
    return None
def build(k, c, depth):
    sk = skip(k, c)
    if sk: return ('near', c, sk)
    lf = try_cell(k, c)
    if lf: return lf
    assert depth < MAXD, (k, c)
    mids = [(lo + hi) / 2 for lo, hi in c]
    return ('split', c, mids, [build(k, list(ch), depth + 1) for ch in product(*[((lo, m), (m, hi)) for (lo, hi), m in zip(c, mids)])])
