"""Order six box V = (1, 2, 3, 4, 5 + d, 6 + e), 0 <= d, e <= 1, gamma = 1 + e - d > 0 (E1094).
(1) Corner wedge gamma <= 1/2: per-lap lemma witness, exact, on random rational points.
(2) Compact remainder gamma >= 1/2: exact cell certificate for subjects A = 5 + d and B = 6 + e.
    A cell is a rational box.  A witness is (reading i, integer j, s in {1/6, 5/6}): t = (j + s)/r_i.
    Every reading is affine in (d, e), so 'r_k t in [m + 1/6, m + 5/6]' is the affine pair
    (m + 1/6) r_i <= (j + s) r_k <= (m + 5/6) r_i; it holds on the cell iff it holds at the four vertices.
    Cells with max gamma <= 1/2 are left to (1).  Cells that need depth > MAXD are reported."""
from fractions import Fraction as F
from math import floor, ceil
import random, sys

n = 6; R = F(1, 6)
def clear(x):
    f = x - floor(x); return R <= f <= 1 - R

def readings(sub, d, e):
    g = 1 + e - d
    if sub == 'A': return [1 + d, 2 + d, 3 + d, 4 + d, g]
    return [2 + e, 3 + e, 4 + e, 5 + e, g]

# (1) corner wedge
random.seed(2); bad = 0; N = 0
for _ in range(3000):
    g = F(random.randint(1, 500), 1000); e = F(random.randint(0, 1000), 1000) * min(1, g)
    d = 1 + e - g
    if not (0 <= d <= 1): continue
    a, b = 1 - d, e; N += 1
    for sub, c in (('A', -a), ('B', b)):
        m = ceil(1 / (n * g)); w = (c * m) % 1          # core-reading offset at the integer time m
        tau = F(0) if R <= w <= 1 - R else ((R - w) if w < R else (1 + R - w)) / (2 + c)
        t = m + tau
        bad += not all(clear(r * t) for r in readings(sub, d, e))
print(f"(1) gamma <= 1/2: {N} random points, both outsiders, per-lap witness at the first integer time of the pair window: failures {bad}")

# (2) cell certificate
TMAX = 12; MAXD = 14
def verts(c):
    d0, d1, e0, e1 = c; return [(d0, e0), (d0, e1), (d1, e0), (d1, e1)]

def try_witness(sub, c, wit):
    i, j, s = wit; V = verts(c)
    dc, ec = (c[0] + c[1]) / 2, (c[2] + c[3]) / 2
    rc = readings(sub, dc, ec)
    if rc[i] <= 0: return False
    t = (j + s) / rc[i]
    ms = []
    for k in range(5):
        if k == i: continue
        x = rc[k] * t
        if not clear(x): return False
        ms.append((k, floor(x)))
    for (d, e) in V:
        r = readings(sub, d, e)
        if r[i] <= 0: return False
        for k, m in ms:
            if not ((m + R) * r[i] <= (j + s) * r[k] <= (m + 1 - R) * r[i]): return False
    return True

def candidates(sub, c):
    dc, ec = (c[0] + c[1]) / 2, (c[2] + c[3]) / 2
    rc = [float(x) for x in readings(sub, dc, ec)]
    out = []
    for i in range(5):
        for j in range(0, int(TMAX * rc[i]) + 1):
            for s in (R, 1 - R):
                t = (j + float(s)) / rc[i]
                mg = min(min((rc[k] * t) % 1, 1 - (rc[k] * t) % 1) for k in range(5) if k != i)
                if mg >= 1 / 6 - 1e-12: out.append((mg, (i, j, s)))
    out.sort(key=lambda x: -x[0])
    return [w for _, w in out]

stats = {}
def cover(sub, c, depth, hint, fails, used):
    if max(1 + e - d for d, e in verts(c)) <= F(1, 2): return
    if hint and try_witness(sub, c, hint): used[hint] = used.get(hint, 0) + 1; stats[sub] += 1; return
    for w in candidates(sub, c)[:40]:
        if try_witness(sub, c, w): used[w] = used.get(w, 0) + 1; stats[sub] += 1; return
    if depth >= MAXD: fails.append(c); return
    d0, d1, e0, e1 = c; dm, em = (d0 + d1) / 2, (e0 + e1) / 2
    cands = candidates(sub, c); h = cands[0] if cands else None
    for q in ((d0, dm, e0, em), (d0, dm, em, e1), (dm, d1, e0, em), (dm, d1, em, e1)):
        if q == (d0, dm, e0, em) or True:
            cover(sub, q, depth + 1, h, fails, used)

for sub in ('A', 'B'):
    stats[sub] = 0; fails = []; used = {}
    cover(sub, (F(0), F(1), F(0), F(1)), 0, None, fails, used)
    print(f"(2) subject {sub}: {stats[sub]} certified cells, {len(used)} distinct witnesses, uncertified cells at depth {MAXD}: {len(fails)}")
    if fails:
        pts = sorted({(c[0], c[2]) for c in fails})
        print("    uncertified cells (lower-left corners, first 12):", [(str(x), str(y)) for x, y in pts[:12]])
        print("    their delta range", str(min(c[0] for c in fails)), str(max(c[1] for c in fails)),
              " eps range", str(min(c[2] for c in fails)), str(max(c[3] for c in fails)))
    sys.stdout.flush()
