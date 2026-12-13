"""v2 of box6_cell_cert_v1 (E1094): cells are convex polygons; the AP corner of each subject is split into two
sectors by a line through the corner, each certified by one witness (vertex check, the same affine argument).
  B = 6 + e at (0, 0): readings 2..5 and gamma = 1 are the AP 1..5.  Split line d = 4e/5.
  A = 5 + d at (1, 1): readings 2..5 and gamma = 1 are the AP 1..5.  Split line 1 - e = (6/5)(1 - d)."""
from fractions import Fraction as F
from math import floor
import sys

R = F(1, 6); TMAX = 12; MAXD = 14; H = F(1, 64)
def clear(x):
    f = x - floor(x); return R <= f <= 1 - R
def readings(sub, d, e):
    g = 1 + e - d
    return [1 + d, 2 + d, 3 + d, 4 + d, g] if sub == 'A' else [2 + e, 3 + e, 4 + e, 5 + e, g]
def centroid(P):
    return sum(p[0] for p in P) / len(P), sum(p[1] for p in P) / len(P)

def try_witness(sub, P, wit):
    i, j, s = wit; dc, ec = centroid(P); rc = readings(sub, dc, ec)
    if rc[i] <= 0: return False
    t = (j + s) / rc[i]; ms = []
    for k in range(5):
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

def candidates(sub, P):
    rc = [float(x) for x in readings(sub, *centroid(P))]; out = []
    for i in range(5):
        if rc[i] <= 0: continue
        for j in range(0, int(TMAX * rc[i]) + 1):
            for s in (R, 1 - R):
                t = (j + float(s)) / rc[i]
                mg = min(min((rc[k] * t) % 1, 1 - (rc[k] * t) % 1) for k in range(5) if k != i)
                if mg >= 1 / 6 - 1e-12: out.append((mg, (i, j, s)))
    out.sort(key=lambda x: -x[0]); return [w for _, w in out]

def certify(sub, P, log):
    for w in candidates(sub, P)[:60]:
        if try_witness(sub, P, w): log.append((P, w)); return True
    return False

def cover(sub, c, depth, fails, log):
    d0, d1, e0, e1 = c
    V = [(d0, e0), (d1, e0), (d1, e1), (d0, e1)]
    if max(1 + e - d for d, e in V) <= F(1, 2): return
    corner = (sub == 'B' and (d0, e0) == (0, 0) and d1 - d0 <= H) or (sub == 'A' and (d1, e1) == (1, 1) and d1 - d0 <= H)
    if corner:
        h = d1 - d0
        if sub == 'B':     # split by d = 4e/5 through (0, 0)
            S1 = [(F(0), F(0)), (h, F(0)), (h, h), (4 * h / 5, h)]          # d >= 4e/5
            S2 = [(F(0), F(0)), (4 * h / 5, h), (F(0), h)]                  # d <= 4e/5
        else:              # x = 1 - d, y = 1 - e; split by y = 6x/5 through (1, 1)
            S1 = [(F(1), F(1)), (1 - h, F(1)), (1 - h, 1 - 6 * h / 5 if 6 * h / 5 <= h else 1 - h), (F(1), 1 - h)]
            x5 = 5 * h / 6                                                   # y = h at x = 5h/6
            S1 = [(F(1), F(1)), (1 - h, F(1)), (1 - h, 1 - h), (1 - x5, 1 - h)]  # y <= 6x/5
            S2 = [(F(1), F(1)), (1 - x5, 1 - h), (F(1), 1 - h)]                  # y >= 6x/5
        ok1 = certify(sub, S1, log); ok2 = certify(sub, S2, log)
        if ok1 and ok2: return
        if depth >= MAXD: fails.append(c); return
    else:
        if certify(sub, V, log): return
        if depth >= MAXD: fails.append(c); return
    dm, em = (d0 + d1) / 2, (e0 + e1) / 2
    for q in ((d0, dm, e0, em), (d0, dm, em, e1), (dm, d1, e0, em), (dm, d1, em, e1)):
        cover(sub, q, depth + 1, fails, log)

for sub in ('A', 'B'):
    fails = []; log = []
    cover(sub, (F(0), F(1), F(0), F(1)), 0, fails, log)
    ws = {w for _, w in log}
    print(f"subject {sub}: {len(log)} certified polygons, {len(ws)} distinct witnesses, uncertified cells: {len(fails)}")
    sec = [(P, w) for P, w in log if len(P) == 3 or (len(P) == 4 and (P[0] in ((0, 0), (1, 1))))]
    for P, (i, j, s) in sec:
        print(f"    corner sector {[(str(a), str(b)) for a, b in P]}: witness t = ({j} + {s})/reading[{i}]")
    if fails: print("    uncertified:", [tuple(map(str, c)) for c in fails[:10]])
    with open(f"box6_cell_cert_v2_{sub}.txt", "w") as fh:
        for P, (i, j, s) in log:
            fh.write(f"{[(str(a), str(b)) for a, b in P]} reading={i} j={j} s={s}\n")
    sys.stdout.flush()
