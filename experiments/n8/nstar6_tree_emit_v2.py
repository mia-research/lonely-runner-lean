#!/usr/bin/env python3
"""nstar6_tree_emit_v2 -- bisection tree, CORNER-certified single-piece leaves (2026-11-29).
Region per band: a in [A, A+1], d1 in [0, 4(A+1)] (b/a <= 5), e in [0, 8A+8] (c <= 5b inside).
Piece validity on a box: the conditions are linear in (a, d1, e), so >= 0 on the box iff >= 0 at
all 8 corners -- O(1) per candidate, no FM.
Caps: cap=inf needs window 2/(3c) (serves ALL d >= c); else leaf needs BOTH a 1/(6c)-window
(serves d <= 2c) and a 1/(15c)-window (serves d <= 5c).  Leaf JSON records the type.
Usage: nstar6_tree_emit_v2.py A MAXDEPTH OUT.json"""
import sys, json, time
from fractions import Fraction as F

Q = F(1, 6)

def blocked(x, lo, hi):
    out = []; m = int((lo * x) // 1) - 2
    while True:
        s, e = (m - Q) / x, (m + Q) / x
        if s > hi: break
        if e > lo: out.append((max(s, lo), min(e, hi)))
        m += 1
    return out

def clear_components(S, lo, hi):
    ivs = [(lo, hi)]
    for x in S:
        bl = sorted(blocked(x, lo, hi))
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

RANGES = ((Q, F(5,6)), (F(7,6), F(11,6)))

def win_pieces4(a, b, c, target):
    S = [F(1), a, b, c]
    out = []
    for ri, (lo, hi) in enumerate(RANGES):
        for (t0, t1) in clear_components(S, lo, hi):
            if t1 - t0 >= target:
                ms = []; ok = True
                for x in S[1:]:
                    p0, p1 = x * t0, x * t1
                    mm = int(p0 // 1); found = None
                    for m in (mm - 1, mm, mm + 1):
                        if p0 >= m + Q and p1 <= m + F(5,6): found = m; break
                    if found is None: ok = False; break
                    ms.append(found)
                if ok: out.append((t0, t1, ms))
    return out

def piece_conditions(t0, t1, ms, K):
    """linear conditions on (a, d1, e); K=None: length 3Lc >= 2 (serves all d); K: KLc >= 1."""
    xs = [(1,0,0), (1,1,0), (1,1,1)]
    out = []
    for i, m in enumerate(ms):
        x = xs[i]
        out.append(((t0*x[0], t0*x[1], t0*x[2]), -(m + Q)))
        out.append(((-t1*x[0], -t1*x[1], -t1*x[2]), (m + F(5,6))))
    L = t1 - t0
    if K is None: out.append(((3*L, 3*L, 3*L), F(-2)))
    else: out.append(((3*K*L, 3*K*L, 3*K*L), F(-1)))
    return out

def holds(con, v): return con[0][0]*v[0] + con[0][1]*v[1] + con[0][2]*v[2] + con[1] >= 0

def corner_ok(pc, cell):
    (a0,a1),(d0,d1),(e0,e1) = cell
    for a in (a0, a1):
        for d1 in (d0, d1):
            for e in (e0, e1):
                for cn in pc:
                    if not holds(cn, (a, d1, e)): return False
    return True

def in_region(cell):
    (a0,a1),(d0,d1),(e0,e1) = cell
    if d0 > 4*a1 + 4 or e0 > 8*A_G + 8: return False   # whole cell outside the box: drop
    return True

A_G = None

def candidates(cell, G):
    (a0,a1),(d0,d1),(e0,e1) = cell
    out = []
    seen = set()
    for a in [a0 + (a1-a0)*F(i, G-1) for i in range(G)]:
        for d1 in [d0 + (d1-d0)*F(i, G-1) for i in range(G)]:
            for e in [e0 + (e1-e0)*F(i, G-1) for i in range(G)]:
                b, c = a + d1, a + d1 + e
                for (t0, t1, ms) in win_pieces4(a, b, c, F(2)/(3*c)):
                    sig = (t0, t1, tuple(ms))
                    if sig not in seen:
                        seen.add(sig); out.append((piece_conditions(t0, t1, ms, None), sig, "inf", None))
                # cap pieces only if needed later; collect lazily
    return out

def candidates_cap(cell, G, K):
    (a0,a1),(d0,d1),(e0,e1) = cell
    out = []; seen = set()
    for a in [a0 + (a1-a0)*F(i, G-1) for i in range(G)]:
        for d1 in [d0 + (d1-d0)*F(i, G-1) for i in range(G)]:
            for e in [e0 + (e1-e0)*F(i, G-1) for i in range(G)]:
                b, c = a + d1, a + d1 + e
                for (t0, t1, ms) in win_pieces4(a, b, c, F(1)/(3*K*c)):
                    sig = (t0, t1, tuple(ms))
                    if sig not in seen:
                        seen.add(sig); out.append((piece_conditions(t0, t1, ms, K), sig, str(K), None))
    return out

def certify(cell, G):
    inf = candidates(cell, G)
    for (pc, sig, typ, _) in inf:
        if corner_ok(pc, cell): return {"type": "inf", "t0": sig[0], "t1": sig[1], "ms": list(sig[2])}
    c2 = candidates_cap(cell, G, 2)
    p2 = None
    for (pc, sig, typ, _) in c2:
        if corner_ok(pc, cell): p2 = sig; break
    if p2 is None: return None
    c5 = candidates_cap(cell, G, 5)
    for (pc, sig, typ, _) in c5:
        if corner_ok(pc, cell):
            return {"type": "pair", "t0a": p2[0], "t1a": p2[1], "msa": list(p2[2]),
                    "t0b": sig[0], "t1b": sig[1], "msb": list(sig[2])}
    return None

def tree(cell, dep, MAXD, stat):
    (a0,a1),(d0,d1),(e0,e1) = cell
    if e1 - e0 > 2 or d1 - d0 > 1.5 or a1 - a0 > 0.5:
        # top of the tree: certification is hopeless on wide cells -- bisect directly
        if dep >= MAXD:
            stat['open'] += 1
            stat['opencells'].append([[str(x) for x in iv] for iv in cell])
            return {"open": [[str(x) for x in iv] for iv in cell]}
        w = [(a1-a0), (d1-d0), (e1-e0)]
        i = max(range(3), key=lambda j: w[j])
        lo, hi = cell[i]; mm = (lo+hi)/2
        children = []
        for half in ((lo, mm), (mm, hi)):
            nc = list(cell); nc[i] = half; children.append(tuple(nc))
        return {"split": [i, str(mm)], "lo": tree(children[0], dep+1, MAXD, stat),
                "hi": tree(children[1], dep+1, MAXD, stat)}
    stat['nodes'] += 1
    if stat['nodes'] % 200 == 0:
        print(f"  ..nodes {stat['nodes']} ok {stat['ok']} open {stat['open']} t={time.time()-t0 if 't0' in dir() else 0:.0f}s", flush=True)
    got = certify(cell, 3)
    if got is None and (a1-a0) < 0.25: got = certify(cell, 5)
    if got is None and (a1-a0) < 0.15: got = certify(cell, 9)
    if got is not None:
        stat['ok'] += 1
        return {"leaf": [[str(x) for x in iv] for iv in cell], "win": got}
    if dep >= MAXD:
        stat['open'] += 1
        stat['opencells'].append([[str(x) for x in iv] for iv in cell])
        return {"open": [[str(x) for x in iv] for iv in cell]}
    (a0,a1),(d0,d1),(e0,e1) = cell
    w = [(a1-a0), (d1-d0), (e1-e0)]
    i = max(range(3), key=lambda j: w[j])
    lo, hi = cell[i]; mm = (lo+hi)/2
    children = []
    for half in ((lo, mm), (mm, hi)):
        nc = list(cell); nc[i] = half; children.append(tuple(nc))
    return {"split": [i, str(mm)], "lo": tree(children[0], dep+1, MAXD, stat),
            "hi": tree(children[1], dep+1, MAXD, stat)}

def leaves(n): return 1 if "leaf" in n else (0 if "open" in n else leaves(n["lo"]) + leaves(n["hi"]))

if __name__ == "__main__":
    A = F(sys.argv[1]); MAXD = int(sys.argv[2]); out = sys.argv[3]
    A_G = A
    cell = ((A, A+1), (F(0), 4*A+4), (F(0), 8*A+8))
    stat = {'ok': 0, 'open': 0, 'opencells': [], 'nodes': 0}
    t0 = time.time()
    tr = tree(cell, 0, MAXD, stat)
    print(f"A={A}: leaves {leaves(tr)} open {stat['open']} nodes {stat['nodes']} ({time.time()-t0:.0f}s)")
    for c in stat['opencells'][:4]: print("   open:", c)
    json.dump({"A": str(A), "tree": tr, "stat": {'ok': stat['ok'], 'open': stat['open']}}, open(out, "w"))
