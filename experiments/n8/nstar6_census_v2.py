#!/usr/bin/env python3
"""nstar6_census_v2 -- corrected census (2026-11-29).
Window pieces for {1,a,b,c} = the exact clear components of the 4-set in the two ranges
(interval arithmetic); target length >= 1/(3c) absorbs the top reading d in [c,5c] by top_sweep
(d sweeps >= 1/3 over J).  Modes: scan, tree, cross.
"""
from fractions import Fraction as F
import sys, itertools, random, time

Q = F(1, 6)
RANGES = ((Q, F(5,6)), (F(7,6), F(11,6)))

def dist6(x): return min(x - (x // 1), 1 - (x - (x // 1)))

def blocked_intervals(x, lo, hi):
    out = []; m = int((lo * x) // 1) - 2
    while True:
        s, e = (m - Q) / x, (m + Q) / x
        if s > hi: break
        if e > lo: out.append((max(s, lo), min(e, hi)))
        m += 1
    return out

def clear_components(S, lo, hi):
    """exact components of {t in [lo,hi] : every s in S has dist6(s t) >= 1/6}; closed intervals."""
    ivs = [(lo, hi)]
    for x in S:
        bl = sorted(blocked_intervals(x, lo, hi))
        nxt = []; cur = None
        for (a0, a1) in ivs:
            cur = a0
            for (s, e) in bl:
                if e <= a0 or s >= a1: continue
                if s > cur: nxt.append((cur, min(s, a1)))
                cur = max(cur, e)
                if cur >= a1: break
            if cur < a1: nxt.append((cur, a1))
        ivs = [(a, b) for (a, b) in nxt if b > a]
        if not ivs: return []
    return ivs

def win_pieces4(a, b, c, target=None):
    """all clear components of {1,a,b,c} of length >= target (default 1/(3c)), with per-component
    shifts; returns list of (t0, t1, ms, rng) or None-marker if no cascade issue."""
    if target is None: target = F(1) / (3 * c)
    S = [F(1), a, b, c]
    out = []
    for ri, (lo, hi) in enumerate(RANGES):
        for (t0, t1) in clear_components(S, lo, hi):
            if t1 - t0 >= target:
                ms = []
                ok = True
                for x in S[1:]:
                    p0, p1 = x * t0, x * t1
                    mm = int((p0 // 1))
                    found = None
                    for m in (mm - 1, mm, mm + 1):
                        if p0 >= m + Q and p1 <= m + F(5,6): found = m; break
                    if found is None: ok = False; break
                    ms.append(found)
                if ok: out.append((t0, t1, ms, ri))
    return out

def decide5(a, b, c, d):
    return any(clear_components([F(1), a, b, c, d], lo, hi) for (lo, hi) in RANGES)

def mode_scan(A, n=3000):
    random.seed(int(A) * 7 + 1)
    tot = wok = 0; fails = []
    d5bad = 0
    for _ in range(n):
        a = A + F(random.randint(0, 1000), 1000)
        d1 = F(random.randint(0, 1000), 1000) * a
        b = a + d1
        e = F(random.randint(0, 2000), 1000) * b
        c = b + e
        tot += 1
        if win_pieces4(a, b, c): wok += 1
        elif len(fails) < 10: fails.append((a, b, c))
        dd = c * F(random.randint(10, 50), 10)
        if not decide5(a, b, c, dd): d5bad += 1
    print(f"A={A}: 4-window(c/3) {wok}/{tot}; decide5 spot-fails {d5bad}")
    for f in fails: print("   no-window at a=%.4f b=%.4f c=%.4f" % tuple(float(x) for x in f))

# ---- FM + tree over (a, d1, e); b = a+d1, c = a+d1+e ----
def piece_conditions(t0, t1, ms):
    xs = [(1,0,0), (1,1,0), (1,1,1)]  # a, b, c as coeffs on (a,d1,e)
    out = []
    for i, m in enumerate(ms):
        x = xs[i]
        out.append(((t0*x[0], t0*x[1], t0*x[2]), -(m + Q), False))
        out.append(((-t1*x[0], -t1*x[1], -t1*x[2]), (m + F(5,6)), False))
    L = t1 - t0
    out.append(((3*L, 3*L, 3*L), -1, False))
    return out

def cell_conditions(cell, cap=None):
    (a0,a1),(d0,d1),(e0,e1) = cell
    out = [((1,0,0), -a0, False), ((-1,0,0), a1, False), ((0,1,0), -d0, False),
           ((0,-1,0), d1, False), ((0,0,1), -e0, False), ((0,0,-1), e1, False)]
    if cap == "c25":  # c <= (5/2) b :  e <= (3/2)(a+d1)
        out.append(((F(-3,2), F(-3,2), F(0)), F(0), False))
    return out

def holds(con, v): return con[0][0]*v[0] + con[0][1]*v[1] + con[0][2]*v[2] + con[1] >= 0

def fm_empty(cons):
    cur = list(cons)
    for var in range(3):
        pos = [cn for cn in cur if cn[0][var] > 0]; neg = [cn for cn in cur if cn[0][var] < 0]
        zer = [cn for cn in cur if cn[0][var] == 0]
        new = list(zer)
        for p in pos:
            for q in neg:
                lp, lq = p[0][var], -q[0][var]
                co = tuple(lq * p[0][k] + lp * q[0][k] for k in range(3))
                new.append((co, lq * p[1] + lp * q[1], p[2] or q[2]))
        seen = set(); cur = []
        for cn in new:
            key = (cn[0], cn[1], cn[2])
            if key not in seen: seen.add(key); cur.append(cn)
        if len(cur) > 8000: return False
    for co, k, st in cur:
        if (st and k <= 0) or ((not st) and k < 0): return True
    return False

def certify(cell, G=5, cap=None):
    (a0,a1),(d0,d1),(e0,e1) = cell
    cand = []
    grids = itertools.product(
        [a0 + (a1-a0)*F(i, G-1) for i in range(G)],
        [d0 + (d1-d0)*F(i, G-1) for i in range(G)],
        [e0 + (e1-e0)*F(i, G-1) for i in range(G)])
    allpts = list(grids)
    for (a, d1_, e) in allpts:
        b, c = a + d1_, a + d1_ + e
        if any(all(holds(cn, (a, d1_, e)) for cn in pc) for pc in cand): continue
        for (t0, t1, ms, ri) in win_pieces4(a, b, c):
            pc = piece_conditions(t0, t1, ms)
            cand.append(pc)
            break
    # dedupe pieces by conditions signature
    seen = set(); uniq = []
    for pc in cand:
        sig = tuple((cn[0], cn[1], cn[2]) for cn in pc)
        if sig in seen: continue
        seen.add(sig); uniq.append(pc)
    if not uniq: return False, 0
    verts = [(a, d, e) for a in (a0, a1) for d in (d0, d1) for e in (e0, e1)]
    viol = []
    base = cell_conditions(cell, cap)
    for pc in uniq:
        vv = [cn for cn in pc if not all(holds(cn, v) for v in verts)]
        if not vv: return True, len(uniq)
        viol.append(vv)
    combos = 1
    for vv in viol: combos *= len(vv)
    if combos > 20000: return False, len(uniq)
    for ch in itertools.product(*viol):
        neg = [(tuple(-x for x in cn[0]), -cn[1], True) for cn in ch]
        if not fm_empty(list(base) + neg):
            return False, len(uniq)
    return True, len(uniq)

def tree(cell, dep, MAXD, stat, G=5, cap=None):
    ok, k = certify(cell, G, cap)
    if ok: stat['ok'] += 1; return 1
    if dep >= MAXD: stat['open'] += 1; stat['cells'].append(cell); return 0
    (a0,a1),(d0,d1),(e0,e1) = cell
    w = [(a1-a0), (d1-d0)*float(max(1, a0)), (e1-e0)]
    i = max(range(3), key=lambda j: w[j])
    lo, hi = cell[i]; m = (lo+hi)/2
    r = 0
    for half in ((lo, m), (m, hi)):
        nc = list(cell); nc[i] = half
        r += tree(tuple(nc), dep+1, MAXD, stat, G, cap)
    return r

def mode_tree(A, MAXD, G):
    # slab band: a in [A, A+1], b/a in [1,2] minus rot_low carve (d1 <= 2a/(a+5)),
    # c/b in [1, 5/2): d1 in [2A/(A+5), A], e in [0, (3/2)b] with the linear cap
    dlo = 2 * F(A) / (A + 5)
    cell = ((F(A), F(A)+1), (dlo, F(A)), (F(0), F(3) * (2 * A + 1) / 2))
    stat = {'ok': 0, 'open': 0, 'cells': []}
    t0 = time.time()
    leaves = tree(cell, 0, MAXD, stat, G, "c25")
    print(f"A={A} d1/a in [{float(dlo/A):.3f},1] c/b in [1,2.5]: leaves {leaves} cells ok {stat['ok']} open {stat['open']} ({time.time()-t0:.0f}s)")
    for c in stat['cells'][:5]: print("   open:", [[str(x) for x in iv] for iv in c])

def mode_cross(A, n=800):
    """end-to-end: where the 4-window exists, is decide5 with d in [c, 5c] always clear?"""
    random.seed(int(A) + 3)
    bad = 0
    for _ in range(n):
        a = A + F(random.randint(0, 1000), 1000)
        b = a + F(random.randint(0, 1000), 1000) * a
        c = b + F(random.randint(0, 2000), 1000) * b
        if not win_pieces4(a, b, c): continue
        for dmult in (F(1), F(2), F(3), F(5)):
            if not decide5(a, b, c, c * dmult): bad += 1; print("  CROSS FAIL", float(a), float(b), float(c), str(dmult))
    print(f"A={A}: cross-check fails {bad}")

if __name__ == "__main__":
    m = sys.argv[1]
    if m == "scan": mode_scan(F(sys.argv[2]))
    elif m == "tree": mode_tree(F(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif m == "cross": mode_cross(F(sys.argv[2]))
