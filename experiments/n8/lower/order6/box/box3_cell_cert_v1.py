"""Three-coordinate box (E1096): V = (1, ..., n-3, n-2+d1, n-1+d2, n+d3), 0 <= d_i <= 1.
Collision lines: d1 = 1, d2 = 0 (runners n-2+d1 = n-1+d2) and d2 = 1, d3 = 0.
Exact certificate as in box_cell_cert_v3, on rational cubes (8 vertices, affine constraints).
Skip rule: a subject in a displaced pair whose gap on the cell is at most G is skipped (it needs a
near-collision argument, not supplied here).  Every other (subject, cell) must be certified.
Reports uncertified cells by location."""
from fractions import Fraction as F
from math import floor
from itertools import product
import sys

def run(n, G, MAXD, TMAX=16):
    R = F(1, n); D = 3
    V = [(F(i + 1), (F(0),) * D) for i in range(n - D)] + \
        [(F(n - D + 1 + q), tuple(F(1) if r == q else F(0) for r in range(D))) for q in range(D)]
    def ev(a, x): return a[0] + sum(c * xi for c, xi in zip(a[1], x))
    def rd(k, o):
        s = 1 if o > k else -1
        return (s * (V[o][0] - V[k][0]), tuple(s * (a - b) for a, b in zip(V[o][1], V[k][1])))
    def clear(x):
        f = x - floor(x); return R <= f <= 1 - R
    def verts(c): return list(product(*[(lo, hi) for lo, hi in c]))
    def cen(c): return tuple((lo + hi) / 2 for lo, hi in c)
    pairs = [(n - 3, n - 2), (n - 2, n - 1)]     # adjacent displaced runners that can collide
    def skip(k, c):
        for p, q in pairs:
            if k in (p, q) and max(ev(rd(p, q), x) for x in verts(c)) <= G: return True
        return False
    def try_w(k, c, w):
        oi, j, s = w; q = j + s; x0 = cen(c); ri = ev(rd(k, oi), x0)
        if ri <= 0: return False
        t = q / ri; ms = {}
        for o in range(n):
            if o in (k, oi): continue
            y = ev(rd(k, o), x0) * t
            if not clear(y): return False
            ms[o] = floor(y)
        for x in verts(c):
            r_i = ev(rd(k, oi), x)
            if r_i <= 0: return False
            for o, m in ms.items():
                r = ev(rd(k, o), x)
                if not ((m + R) * r_i <= q * r <= (m + 1 - R) * r_i): return False
        return True
    def cands(k, c):
        x0 = tuple(map(float, cen(c)))
        rc = {o: float(rd(k, o)[0]) + sum(float(a) * b for a, b in zip(rd(k, o)[1], x0)) for o in range(n) if o != k}
        out = []
        for oi, ri in rc.items():
            if ri <= 1e-9: continue
            for j in range(0, int(TMAX * ri) + 1):
                for s in (R, 1 - R):
                    t = (j + float(s)) / ri
                    mg = min(min((rc[o] * t) % 1, 1 - (rc[o] * t) % 1) for o in rc if o != oi)
                    if mg >= float(R) - 1e-12: out.append((mg, (oi, j, s)))
        out.sort(key=lambda x: -x[0]); return [w for _, w in out]
    res = {}
    for k in range(n):
        fails = []; ncert = [0]
        def cover(c, depth):
            if skip(k, c): return
            for w in cands(k, c)[:40]:
                if try_w(k, c, w): ncert[0] += 1; return
            if depth >= MAXD: fails.append(c); return
            mids = [(lo + hi) / 2 for lo, hi in c]
            for ch in product(*[((lo, m), (m, hi)) for (lo, hi), m in zip(c, mids)]):
                cover(list(ch), depth + 1)
        cover([(F(0), F(1))] * D, 0)
        res[k] = (ncert[0], fails)
        line = f"  n={n} subject {k} (speed {V[k][0]}{'+d' + str(k - (n - D) + 1) if k >= n - D else ''}): {ncert[0]} cubes, uncertified {len(fails)}"
        if fails:
            lo = [min(c[i][0] for c in fails) for i in range(D)]; hi = [max(c[i][1] for c in fails) for i in range(D)]
            line += f", in d1 [{lo[0]},{hi[0]}] d2 [{lo[1]},{hi[1]}] d3 [{lo[2]},{hi[2]}]"
            pts = sorted({tuple(c[i][0] for i in range(D)) for c in fails})[:6]
            line += f"; e.g. {[tuple(map(str, p)) for p in pts]}"
        print(line); sys.stdout.flush()
    return res

for n in map(int, sys.argv[1:]):
    run(n, G=F(1, 4), MAXD=7)
