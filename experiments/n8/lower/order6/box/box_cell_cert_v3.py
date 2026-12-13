"""Order-n two-coordinate box V = (1, ..., n-2, n-1+d, n+e), 0 <= d, e <= 1, gamma = 1 + e - d > 0 (E1094).
Every subject: exact convex-polygon certificate (vertex check of affine constraints, as in v2).
Outsiders: cells with max gamma <= g0(n) are left to the per-lap corollary, where
  g0 = min(2/(n-2), (n-2)/(n+1), (n-2)(n-3)/(n^2-2n-2)).
Core subjects: the whole square, except the excluded corner (1, 0) where gamma = 0 is never an
admissible point; cells there are certified only if a witness holds at all their vertices.
At a corner where a cell fails, the corner square is split by a line through the corner of direction (p, q),
p, q in 1..2n, and both sectors must be certified."""
from fractions import Fraction as F
from math import floor
import sys

def run(n, TMAX=16, MAXD=13, out=None):
    R = F(1, n)
    def clear(x):
        f = x - floor(x); return R <= f <= 1 - R
    core = list(range(1, n - 1))
    def readings(sub, d, e):
        g = 1 + e - d; A = n - 1 + d; B = n + e
        if sub == 'A': return [A - j for j in core] + [g]
        if sub == 'B': return [B - j for j in core] + [g]
        i = sub; return [abs(i - j) for j in core if j != i] + [A - i, B - i]
    def cen(P): return sum(p[0] for p in P) / len(P), sum(p[1] for p in P) / len(P)
    def try_w(sub, P, w):
        i, j, s = w; rc = readings(sub, *cen(P))
        if rc[i] <= 0: return False
        t = (j + s) / rc[i]; ms = []
        for k in range(len(rc)):
            if k == i: continue
            x = rc[k] * t
            if not clear(x): return False
            ms.append((k, floor(x)))
        for (d, e) in P:
            r = readings(sub, d, e)
            if r[i] <= 0: return False
            for k, m in ms:
                if not ((m + R) * r[i] <= (j + s) * r[k] <= (m + 1 - R) * r[i]): return False
        return True
    def cands(sub, P):
        rc = [float(x) for x in readings(sub, *cen(P))]; o = []
        for i in range(len(rc)):
            if rc[i] <= 0: continue
            for j in range(0, int(TMAX * rc[i]) + 1):
                for s in (R, 1 - R):
                    t = (j + float(s)) / rc[i]
                    mg = min(min((rc[k] * t) % 1, 1 - (rc[k] * t) % 1) for k in range(len(rc)) if k != i)
                    if mg >= float(R) - 1e-12: o.append((mg, (i, j, s)))
        o.sort(key=lambda x: -x[0]); return [w for _, w in o]
    def cert(sub, P, log):
        for w in cands(sub, P)[:60]:
            if try_w(sub, P, w): log.append((P, w)); return True
        return False
    g0 = min(F(2, n - 2), F(n - 2, n + 1), F((n - 2) * (n - 3), n * n - 2 * n - 2))
    def sectors(c, corner):
        d0, d1, e0, e1 = c; h = d1 - d0; cx, cy = corner
        sx = 1 if cx == d0 else -1; sy = 1 if cy == e0 else -1
        for p in range(1, 2 * n + 1):
            for q in range(1, 2 * n + 1):
                # line from the corner in direction (sx p, sy q), clipped to the corner square
                if p >= q: X = (cx + sx * h, cy + sy * h * F(q, p))
                else: X = (cx + sx * h * F(p, q), cy + sy * h)
                c1 = (cx + sx * h, cy); c2 = (cx + sx * h, cy + sy * h); c3 = (cx, cy + sy * h)
                if p >= q: S1 = [corner, c1, X]; S2 = [corner, X, c2, c3] if X != c2 else [corner, X, c3]
                else: S1 = [corner, c1, c2, X] if X != c2 else [corner, c1, X]; S2 = [corner, X, c3]
                yield (p, q), S1, S2
    def cover(sub, c, depth, fails, log, splits):
        d0, d1, e0, e1 = c; V = [(d0, e0), (d1, e0), (d1, e1), (d0, e1)]
        if sub in ('A', 'B') and max(1 + e - d for d, e in V) <= g0: return
        if sub not in ('A', 'B') and (d1, e0) == (1, 0) and max(1 + e - d for d, e in V) <= 0: return
        if cert(sub, V, log): return
        corners = [p for p in V if p in ((0, 0), (1, 1), (0, 1), (1, 0))]
        if corners and depth >= 6:
            for pq, S1, S2 in sectors(c, corners[0]):
                l1, l2 = [], []
                if cert(sub, S1, l1) and cert(sub, S2, l2):
                    log += l1 + l2; splits.append((corners[0], pq, d1 - d0)); return
        if depth >= MAXD: fails.append(c); return
        dm, em = (d0 + d1) / 2, (e0 + e1) / 2
        for q in ((d0, dm, e0, em), (d0, dm, em, e1), (dm, d1, e0, em), (dm, d1, em, e1)):
            cover(sub, q, depth + 1, fails, log, splits)
    tot = 0; allok = True
    for sub in core + ['A', 'B']:
        fails, log, splits = [], [], []
        cover(sub, (F(0), F(1), F(0), F(1)), 0, fails, log, splits)
        tot += len(log)
        name = sub if isinstance(sub, str) else f"core {sub}"
        line = f"  n={n} {name}: {len(log)} polygons, uncertified {len(fails)}"
        if splits: line += f", corner splits {[(tuple(map(str, cr)), pq, str(h)) for cr, pq, h in splits]}"
        if fails:
            allok = False
            line += f", uncertified near d in [{min(c[0] for c in fails)}, {max(c[1] for c in fails)}], e in [{min(c[2] for c in fails)}, {max(c[3] for c in fails)}]"
        print(line); sys.stdout.flush()
        if out:
            for P, (i, j, s) in log:
                out.write(f"n={n} sub={name} P={[(str(a), str(b)) for a, b in P]} reading={i} j={j} s={s}\n")
    print(f"n={n}: g0 = {g0}; total polygons {tot}; complete: {allok}"); sys.stdout.flush()

with open("box_cell_cert_v3_polygons.txt", "w") as out:
    for n in map(int, sys.argv[1:]):
        run(n, out=out)
