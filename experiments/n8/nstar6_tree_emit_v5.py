#!/usr/bin/env python3
"""nstar6_tree_emit_v5 -- v4 + strip-plane pre-cut + certification-aware split score (2026-12-06).

Over v4 (the range fix + the strip carve), two efficiency changes, both SOUND (the leaf
certificate is unchanged: mixed-endpoint cap-1 window over the whole box):

1. ROOT CELL covers the band's whole cluster slice: t in [0, 20(A+1)] (cluster t < 4b with
   b <= 5(A+1) inside the s-range), so the U2 hole (b in (2(A+1), 2.5(A+1)), t in
   (8(A+1), 4b)) is inside the tree's region.

2. STRIP-PLANE PRE-CUT: when a cell straddles the strip plane t = 4a+4s (i.e. the plane's
   value interval [4a0+4s0, 4a1+4s1] meets (t0, t1)), cut t at 4a0+4s0 first: the t <= 4a0+4s0
   part has c <= 5b everywhere (cluster-side); the rest recurses (and drops as 'strip' once
   t0 >= 4a1+4s1).  This stops the old behaviour of bisecting 70%+ out-of-region volume.
   (Boundary c = 5b points in a leaf are harmless: the leaf's certificate covers them; the
   Lean band totality only invokes leaves under its c < 5*b hypothesis.)

3. SPLIT SCORE: split the dimension maximizing width * reading magnitude (a: a_hi, s: b_hi,
   t: c_hi) -- the mixed-arc misalignment over a box scales with that product -- instead of
   raw width.  Certified leaves get bigger; leaf counts drop.

Usage: nstar6_tree_emit_v5.py A MAXDEPTH OUT.json"""
import sys, json, time
from fractions import Fraction as F

Q = F(1, 6)
RANGES = ((F(1, 6), F(5, 6)), (F(7, 6), F(11, 6)))


def mixed_components(xlo, xhi, lo, hi):
    out = []
    m_lo = int((lo * xhi) // 1) - 2
    m_hi = int((hi * xlo) // 1) + 2
    for m in range(m_lo, m_hi + 1):
        mf = F(m)
        s = (mf + Q) / xlo
        e = (mf + 5 * Q) / xhi
        if e <= lo or s >= hi:
            continue
        s_c = s if s > lo else lo
        e_c = e if e < hi else hi
        if e_c > s_c:
            out.append((s_c, e_c))
    return out


def components_allcorner(box3, lo, hi):
    ivs = [(lo, hi)]
    for (xlo, xhi) in box3:
        arcs = mixed_components(xlo, xhi, lo, hi)
        if not arcs:
            return []
        nxt = []
        for (a0, a1) in ivs:
            for (s, e) in arcs:
                lo2 = max(a0, s)
                hi2 = min(a1, e)
                if lo2 < hi2:
                    nxt.append((lo2, hi2))
        nxt.sort()
        merged = []
        for (u, v) in nxt:
            if merged and u <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], v))
            else:
                merged.append((u, v))
        ivs = merged
        if not ivs:
            return []
    return ivs


def shifts_for(box3, w0, w1):
    ms = []
    for (xlo, xhi) in box3:
        m = int((xlo * w0 - Q) // 1)
        if (m + Q) <= xlo * w0 and xhi * w1 <= m + 5 * Q:
            ms.append(m)
        else:
            return None
    return ms


def certify_box(box3):
    c_lo = box3[2][0]
    target = F(1) / (3 * c_lo)
    for ri, (lo, hi) in enumerate(RANGES):
        for (w0, w1) in components_allcorner(box3, lo, hi):
            if w1 - w0 >= target:
                ms = shifts_for(box3, w0, w1)
                if ms is not None:
                    return {"type": "all", "t0": w0, "t1": w1, "ms": list(ms), "range": ri}
    return None


def tree(cell, dep, MAXD, stat):
    (a0, a1), (s0, s1), (t0, t1) = cell
    if t0 >= 4 * a1 + 4 * s1:
        stat['strip'] += 1
        return {"strip": [[str(x) for x in iv] for iv in cell]}
    # strip-plane pre-cut: the plane t = 4a+4s takes values in [4a0+4s0, 4a1+4s1]
    p0, p1 = 4 * a0 + 4 * s0, 4 * a1 + 4 * s1
    if p0 > t0 and p0 < t1:
        nc = list(cell); nc[2] = (t0, p0)
        return {"split": [2, str(p0)], "lo": tree(tuple(nc), dep + 1, MAXD, stat),
                "hi": tree((cell[0], cell[1], (p0, t1)), dep + 1, MAXD, stat)}
    box3 = ((a0, a1), (a0 + s0, a1 + s1), (a0 + s0 + t0, a1 + s1 + t1))
    got = certify_box(box3)
    if got is not None:
        stat['ok'] += 1
        return {"leaf": [[str(x) for x in iv] for iv in cell], "win": got}
    if dep >= MAXD:
        stat['open'] += 1
        stat['opencells'].append([[str(x) for x in iv] for iv in cell])
        return {"open": [[str(x) for x in iv] for iv in cell]}
    # certification-aware split score: width * reading magnitude (b = a+s, c = a+s+t)
    b_hi, c_hi = a1 + s1, a1 + s1 + t1
    w = [(a1 - a0) * a1, (s1 - s0) * b_hi, (t1 - t0) * c_hi]
    i = max(range(3), key=lambda j: w[j])
    lo, hi = cell[i]
    mm = (lo + hi) / 2
    children = []
    for half in ((lo, mm), (mm, hi)):
        nc = list(cell); nc[i] = half
        children.append(tuple(nc))
    return {"split": [i, str(mm)], "lo": tree(children[0], dep + 1, MAXD, stat),
            "hi": tree(children[1], dep + 1, MAXD, stat)}


def leaves(n):
    return 1 if "leaf" in n else (0 if ("open" in n or "strip" in n)
                                  else leaves(n["lo"]) + leaves(n["hi"]))


def verify_leaf(L):
    box = [(F(iv[0]), F(iv[1])) for iv in L["leaf"]]
    win = L["win"]
    w0, w1 = F(win["t0"]), F(win["t1"])
    ri = win["range"]
    lo, hi = RANGES[ri]
    n = 0
    assert lo <= w0 and w1 <= hi, "reading-1 arc violated"
    n += 1
    a0, a1 = box[0]; s0, s1 = box[1]; t0, t1 = box[2]
    b0, b1 = a0 + s0, a1 + s1
    c0, c1 = b0 + t0, b1 + t1
    for (xlo, xhi), m in zip(((a0, a1), (b0, b1), (c0, c1)), win["ms"]):
        m = F(m)
        assert (m + Q) <= xlo * w0 and xhi * w1 <= m + 5 * Q, "shift arc violated"
        n += 2
    assert F(1) / (3 * c0) <= w1 - w0, "cap-1 length violated at c_lo"
    n += 1
    return n


if __name__ == "__main__":
    A = F(sys.argv[1]); MAXD = int(sys.argv[2]); out = sys.argv[3]
    cell = ((A, A + 1), (F(0), 4 * A + 4), (F(0), 20 * A + 20))
    stat = {'ok': 0, 'open': 0, 'strip': 0, 'opencells': []}
    t0w = time.time()
    tr = tree(cell, 0, MAXD, stat)
    checks = [0]
    def vwalk(nd):
        if "leaf" in nd:
            checks[0] += verify_leaf(nd)
        elif "open" not in nd and "strip" not in nd:
            vwalk(nd["lo"]); vwalk(nd["hi"])
    vwalk(tr)
    print(f"A={A}: leaves {leaves(tr)} open {stat['open']} strip {stat['strip']} "
          f"({time.time()-t0w:.0f}s, {checks[0]} corner checks, 0 violations)")
    for c in stat['opencells'][:4]:
        print("   open:", c)
    json.dump({"A": str(A), "MAXD": MAXD, "tree": tr,
               "stat": {'ok': stat['ok'], 'open': stat['open'], 'strip': stat['strip']},
               "checks": checks[0]},
              open(out, "w"), default=str)
