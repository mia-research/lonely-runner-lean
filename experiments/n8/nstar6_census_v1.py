#!/usr/bin/env python3
"""nstar6_census_v1 -- case census for NStarK 6 (2026-11-29).
Object: sets {1,a,b,c,d}, 1<=a<=b<=c<=d, a 1/6-clear instant in [1/6,5/6] u [7/6,11/6].
Skeleton measured here (exact Fractions):
  top_sweep: if {1,a,b,c} is clear on a whole window J, |J| >= 1/(3c), J in range, then the 5-set
  is 1/6-clear (d sweeps >= 1/3 over J: its blocked arc).  So level 6 reduces to WINDOW pieces for
  the 4-set {1,a,b,c} with |J| >= 1/(3c); the d-direction (d/c in [1,5]) is absorbed.
Families probed (level-6 constants):
  fast_interior6: c > 5b  (NStarK 5 + 1/30 margin window, |J| = 1/(15b) >= 1/(3d) since d > 5b)
  wide6: b >= 2a, c >= 3b, a >= 5/2 (arc n0, b-stretch >= 1/3, c-sweep >= 1)
  rot_low6: a >= 5/2, (b-a)(a+5) <= 2a, c >= 3b (phase in window at arc n0)
Measured per band: cascade window-piece success (|J| >= 1/(3c)), family boundaries, and an
FM bisection-tree census (union of window pieces) on the residual cluster.
Usage: nstar6_census_v1.py MODE args...
"""
from fractions import Fraction as F
import sys, itertools, math

Q = F(1, 6)          # clearance
QB = F(1, 3)         # blocked arc (2*Q)
R0 = (Q, F(5, 6)); R1 = (F(7, 6), F(11, 6))

def dI(x):
    f = x - math.floor(x) if isinstance(x, float) else x - (x.numerator // x.denominator if False else int(x // 1))
    return f if isinstance(f, float) else min(f, 1 - f)

def dist6(x):  # exact for Fraction
    f = x - (x // 1)
    return min(f, 1 - f)

def good(x): return dist6(x) >= Q

def blocked_intervals(x, lo, hi):
    """open intervals of t in [lo,hi] where x*t is blocked (dist6 < 1/6)."""
    out = []
    m0 = int((lo * x) // 1) - 2
    m = m0
    while True:
        s, e = (m - Q) / x, (m + Q) / x
        if s > hi: break
        if e > lo: out.append((max(s, lo), min(e, hi)))
        m += 1
    return out

def decide(S, lo, hi):
    """clear sub-intervals of [lo,hi] where every s in S is 1/6-clear; returns list or []."""
    ivs = [(lo, hi)]
    for x in sorted(S):
        bl = sorted(blocked_intervals(x, lo, hi))
        nxt = []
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

def decide5(a, b, c, d):
    r = decide([F(1), a, b, c, d], R0[0], R0[1])
    if not r: r = decide([F(1), a, b, c, d], R1[0], R1[1])
    return r

def cascade(S, cap=400):
    """level-6 cascade from theta=1/6; returns landing theta or None."""
    th = Q
    for _ in range(cap):
        blk = [(i, s) for i, s in enumerate(S) if dist6(s * th) < Q]
        if not blk: return th
        th = max((math.floor(float(s * th + Q)) + 1) , 0)  # placeholder replaced below
        return None  # replaced by exact version in v2
    return None

def cascade_exact(S, cap=400):
    th = Q
    for _ in range(cap):
        blk = [(i, s) for i, s in enumerate(S) if dist6(s * th) < Q]
        if not blk: return th
        best = None
        for i, s in blk:
            # next opening: (floor(s*th + Q) + Q)/s
            k = (s * th + Q) // 1
            t = (k + Q) / s
            if best is None or t > best: best = t
        th = best
    return None

def win_piece4(a, b, c):
    """window piece for {1,a,b,c}: maximal J around the cascade landing with 1,a,b,c clear on J
    and J inside one of the ranges; returns (t0,t1) or None.  Target |J| >= 1/(3c)."""
    S = [F(1), a, b, c]
    th = cascade_exact(S)
    if th is None: return None
    # range containing th
    rng = R0 if R0[0] <= th <= R0[1] else (R1 if R1[0] <= th <= R1[1] else None)
    if rng is None: return None
    rho = min(rng[1] - th, th - rng[0])
    for x in S:
        p = x * th
        fl = p // 1
        frac = p - fl
        # distance to good-arc edges [m+1/6, m+5/6]
        slack = min(frac - Q, F(5,6) - frac)
        if slack < 0: return None
        rho = min(rho, slack / x)
    if rho < 0: return None
    return (th - rho, th + rho)

# ---------------- FM over variables (a, d1, e); b = a + d1, c = a + d1 + e ----------------
def lin_x(i):  # reading as coeff vector over (a, d1, e) + const
    return [(1,0,0,0), (1,1,0,0), (1,1,1,0)][i]  # index 0..2 -> a, b, c

def piece_conditions(pc):
    """pc = (s_i, t0, t1, m); conditions on v=(a,d1,e): each a list of (coeffs(3), const) meaning
    coeffs.v + const >= 0."""
    s_i, t0, t1, ms = pc
    out = []
    xs = [(1,0,0,0), (1,1,0,0), (1,1,1,0)]  # a, b, c
    for i, m in enumerate(ms):
        x = xs[i]
        # x*t0 >= m + 1/6 ;  x*t1 <= m + 5/6
        out.append(([t0 * x[0], t0 * x[1], t0 * x[2]], -(m + Q)))
        out.append(([-t1 * x[0], -t1 * x[1], -t1 * x[2]], (m + F(5,6))))
    # length: 3*c*(t1-t0) >= 1
    L = t1 - t0
    out.append(([3 * L, 3 * L, 3 * L], -1))
    return out

def cell_conditions(cell):
    (a0,a1),(d0,d1),(e0,e1) = cell
    return [([1,0,0], -a0), ([-1,0,0], a1), ([0,1,0], -d0), ([0,-1,0], d1),
            ([0,0,1], -e0), ([0,0,-1], e1)]

def fm_empty(cons):
    """cons: (coeffs[3], const, strict); True iff empty."""
    cur = [(c[0], c[1], st) for (c, st) in cons] if cons and isinstance(cons[0], tuple) and len(cons[0]) == 2 and not isinstance(cons[0][0], tuple) else cons
    # normalize: accept [(coeffs, const, strict)]
    cur = list(cons)
    for var in range(3):
        pos = [c for c in cur if c[0][var] > 0]; neg = [c for c in cur if c[0][var] < 0]
        zer = [c for c in cur if c[0][var] == 0]
        new = list(zer)
        for p in pos:
            for q in neg:
                lp, lq = p[0][var], -q[0][var]
                co = [lq * p[0][k] + lp * q[0][k] for k in range(3)]
                new.append((co, lq * p[1] + lp * q[1], p[2] or q[2]))
        seen = set(); cur = []
        for c in new:
            key = (tuple(c[0]), c[1], c[2])
            if key not in seen: seen.add(key); cur.append(c)
        if len(cur) > 6000: return False
    for co, k, st in cur:
        if (st and k <= 0) or ((not st) and k < 0): return True
    return False

def rd(v): return (F(1), v[0], v[0]+v[1], v[0]+v[1]+v[2])  # (1,a,b,c)

def piece_at_pt(v):
    a, d1, e = v
    b, c = a + d1, a + d1 + e
    J = win_piece4(a, b, c)
    if J is None: return None
    t0, t1 = J
    # range/shift of reading 1
    m0 = 0 if t0 >= R0[0] - 0 and t1 <= R0[1] else (1 if t0 >= R1[0] and t1 <= R1[1] else None)
    if m0 is None: return None
    ms = []
    for x in (a, b, c):
        p0, p1 = x * t0, x * t1
        # both endpoints in the SAME good arc [m+1/6, m+5/6]
        mm0 = int((p0 // 1))
        cand = None
        for m in (mm0 - 1, mm0, mm0 + 1):
            if (m + Q) <= p0 + 1 and p1 <= (m + F(5,6)) + 1 and (m + Q) <= p0 and p1 <= (m + F(5,6)):
                cand = m; break
        if cand is None: return None
        ms.append(cand)
    if t1 - t0 < F(1, 1) / (3 * c): return None
    return (0, t0, t1, ms)

def certify(cell, G=7):
    (a0,a1),(d0,d1),(e0,e1) = cell
    pts = [[a0 + (a1-a0)*F(i, G-1) for i in range(G)] for _ in range(1)]
    grids = itertools.product(
        [a0 + (a1-a0)*F(i, G-1) for i in range(G)],
        [d0 + (d1-d0)*F(i, G-1) for i in range(G)],
        [e0 + (e1-e0)*F(i, G-1) for i in range(G)])
    cand = []
    for v in grids:
        p = piece_at_pt(v)
        if p is None: continue
        if any(all(sum(k*x for k, x in zip(con[0], v)) + con[1] >= 0 for con in piece_conditions(p))
               for p in cand): continue
        cand.append(p)
    base = [(con, False) for con in cell_conditions(cell)]
    # one-piece check at cell vertices
    verts = [(a, d, e) for a in (a0, a1) for d in (d0, d1) for e in (e0, e1)]
    viol = []
    for p in cand:
        cs = piece_conditions(p)
        vv = [con for con in cs if not all(sum(k*x for k, x in zip(con[0], v)) + con[1] >= 0 for v in verts)]
        if not vv: return True, len(cand)
        viol.append(vv)
    if not cand: return False, 0
    combos = 1
    for vv in viol: combos *= len(vv)
    if combos > 5000: return False, len(cand)
    for ch in itertools.product(*viol):
        neg = [((-con[0], -con[1]), True) for con in ch]
        if not fm_empty(base + neg): return False, len(cand)
    return True, len(cand)

def tree(cell, dep, MAXD, stat):
    ok, k = certify(cell)
    if ok:
        stat['ok'] += 1
        return 1
    if dep >= MAXD:
        stat['open'] += 1; stat['open_cells'].append(cell); return 0
    (a0,a1),(d0,d1),(e0,e1) = cell
    w = [(a1-a0), (d1-d0)*max(1, float(a0)), (e1-e0)]
    i = max(range(3), key=lambda j: w[j])
    cells = []
    lo, hi = cell[i]; m = (lo+hi)/2
    for half in ((lo, m), (m, hi)):
        nc = list(cell); nc[i] = half; cells.append(tuple(nc))
    return tree(cells[0], dep+1, MAXD, stat) + tree(cells[1], dep+1, MAXD, stat)

# ---------------- MODES ----------------
def mode_sanity(step):
    """decide5 on a grid of the slow region; report any counterexample."""
    bad = 0; n = 0
    vals = [F(1), F(3,2), F(2), F(5,2), F(3), F(4), F(6), F(9), F(13), F(20), F(31)]
    for a in vals:
        for rb in [F(1), F(3,2), F(2), F(3), F(5)]:
            b = a * rb
            for rc in [F(1), F(2), F(3), F(5)]:
                c = b * rc
                for rd_ in [F(1), F(2), F(3), F(5)]:
                    d = c * rd_
                    n += 1
                    if not decide5(a, b, c, d):
                        bad += 1
                        if bad <= 5: print("  COUNTEREXAMPLE:", [str(x) for x in (a,b,c,d)])
    print(f"sanity: {n} tuples, counterexamples {bad}")

def mode_scan(A):
    """window-piece success over (d1, e) for a in [A, A+1]: empirical family map."""
    import random
    random.seed(int(A))
    tot = ok = 0
    fam = {"rot_low": 0, "wide": 0, "other_ok": 0, "fail": 0}
    fails_hi_e = []
    for _ in range(2000):
        a = A + F(random.randint(0, 1000), 1000)
        d1 = F(random.randint(0, 1000), 1000) * a  # 0 .. a  (b/a in [1,2])
        b = a + d1
        e = F(random.randint(0, 2000), 1000) * b  # 0 .. 2b  (c/b in [1,3])
        c = b + e
        tot += 1
        J = win_piece4(a, b, c)
        rl = (a + F(5)) * d1 <= 2 * a
        wd = b >= 2 * a and c >= 3 * b
        if J is not None:
            ok += 1
            if rl: fam["rot_low"] += 1
            elif wd: fam["wide"] += 1
            else: fam["other_ok"] += 1
        else:
            fam["fail"] += 1
            if len(fails_hi_e) < 8: fails_hi_e.append((a, d1, e))
    print(f"A={A}: cascade window pieces {ok}/{tot}; inside rot_low {fam['rot_low']}, inside wide {fam['wide']}, ok elsewhere {fam['other_ok']}, fail {fam['fail']}")
    for f in fails_hi_e: print("   fail at a=%.3f d1=%.3f e=%.3f" % tuple(float(x) for x in f))

def mode_tree(A, dmax_num, dmax_den, emax, MAXD, G=7):
    """tree census: a in [A, A+1], d1 in [dlo, dmax], e in [0, emax*b]."""
    # rotation_low carve: d1(a+5) <= 2a  -> d1 <= 2A/(A+5); tree d1 above that (clamped to dmax)
    dlo = min(2 * F(A) / (A + 5), F(dmax_num, dmax_den))
    cell = ((F(A), F(A)+1), (dlo, F(dmax_num, dmax_den)), (F(0), emax))
    stat = {'ok': 0, 'open': 0, 'open_cells': []}
    import time
    t0 = time.time()
    leaves = tree(cell, 0, MAXD, stat)
    print(f"A={A} d1 in [{float(dlo):.3f}, {float(F(dmax_num,dmax_den)):.3f}] e in [0, {float(emax):.2f}b]: leaves {leaves}, open {stat['open']}, {time.time()-t0:.0f}s")
    for c in stat['open_cells'][:6]:
        print("   open:", [[str(x) for x in iv] for iv in c])

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "sanity": mode_sanity(None)
    elif mode == "scan": mode_scan(F(sys.argv[2]))
    elif mode == "tree": mode_tree(F(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), F(sys.argv[5]), int(sys.argv[6]))
