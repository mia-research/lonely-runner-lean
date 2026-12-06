#!/usr/bin/env python3
"""nstar6_tree_emit_v4 -- v3 mixed-endpoint emitter with the range fix + the cluster carve (2026-12-06).

Two changes over v3 (nstar6_tree_emit_v3.py), both soundness/coverage of the TARGET REGION,
not the mixed-endpoint core (which is unchanged and verified):

1. RANGE FIX: v3's R_LO/R_HI were the reading-1 arc EDGES packed as tuples, but certify_box
   enumerated them as HUNTING RANGES: it hunted windows over [1/6, 7/6] and [5/6, 11/6] --
   ranges that stick out of reading 1's good arcs [n+1/6, n+5/6] (the payload's hr1/hr2 in
   Fresh.NStarSixTreeData).  v4 hunts exactly the two arcs: (1/6, 5/6) and (7/6, 11/6).
   (Latent on bands 1-3: 0/12,870 v3 leaves violate the reading-1 arc -- measured 2026-12-06 --
   so v3's landed counts stand; v4 makes the violation structurally impossible and the
   verifier checks the arc at every leaf.)

2. CLUSTER CARVE: the hmid/hct region is c < 5*b (the strip c >= 5*b routes to hfi/rotation in
   sorted6_full).  v3's cells extended to t <= 8(A+1) regardless, so out-of-cluster boxes
   (c/b up to 1+8(A+1)/b, where windows need not exist) burned bisection depth and came back
   "open" forever.  v4 drops any cell that lies ENTIRELY in the strip (t0 >= 4*a1 + 4*s1 at
   every point: c >= 5b throughout) and counts it in stat['strip']; the Lean band totality
   excludes those points by its c < 5*b hypothesis.  Straddling cells stay and must certify.

Output JSON identical shape to v3 plus stat['strip'].
Usage: nstar6_tree_emit_v4.py A MAXDEPTH OUT.json"""
import sys, json, time
from fractions import Fraction as F

Q = F(1, 6)
RANGES = ((F(1, 6), F(5, 6)), (F(7, 6), F(11, 6)))  # reading 1's good arcs (the true ranges)


def mixed_components(xlo, xhi, lo, hi):
    """Clear components (exact) of the mixed-endpoint reading over [lo, hi]:
    good arcs [(m+1/6)/xlo, (m+5/6)/xhi] for integer m (intersection over x in [xlo, xhi]
    of the reading's good arcs)."""
    out = []
    m_lo = int((lo * xhi) // 1) - 2
    m_hi = int((hi * xlo) // 1) + 2
    for m in range(m_lo, m_hi + 1):
        mf = F(m)
        s = (mf + Q) / xlo   # start at x_lo: the largest start
        e = (mf + 5 * Q) / xhi  # end at x_hi: the smallest end
        if e <= lo or s >= hi:
            continue
        s_c = s if s > lo else lo
        e_c = e if e < hi else hi
        if e_c > s_c:
            out.append((s_c, e_c))
    return out


def components_allcorner(box3, lo, hi):
    """Intersection over the three readings of their mixed-endpoint good sets on [lo, hi].
    box3 = ((a_lo, a_hi), (b_lo, b_hi), (c_lo, c_hi))."""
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
    """The m-shifts (per reading) for the window [w0, w1]."""
    ms = []
    for (xlo, xhi) in box3:
        m = int((xlo * w0 - Q) // 1)
        if (m + Q) <= xlo * w0 and xhi * w1 <= m + 5 * Q:
            ms.append(m)
        else:
            return None
    return ms


def certify_box(box3):
    """Sound+complete certification of the box over the three readings; cap-1 target
    1/(3*c_lo) serves every top reading d >= c (win_leaf6_cap with K = 1)."""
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
        # cell entirely in the strip c >= 5b: outside the cluster region (hfi/rotation route)
        stat['strip'] += 1
        return {"strip": [[str(x) for x in iv] for iv in cell]}
    box3 = ((a0, a1), (a0 + s0, a1 + s1), (a0 + s0 + t0, a1 + s1 + t1))
    got = certify_box(box3)
    if got is not None:
        stat['ok'] += 1
        return {"leaf": [[str(x) for x in iv] for iv in cell], "win": got}
    if dep >= MAXD:
        stat['open'] += 1
        stat['opencells'].append([[str(x) for x in iv] for iv in cell])
        return {"open": [[str(x) for x in iv] for iv in cell]}
    w = [(a1 - a0), (s1 - s0), (t1 - t0)]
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
    """Exact corner re-check of one emitted leaf: reading-1 arc, per-reading shifts at the
    box endpoints, and the cap-1 length at c_lo.  Returns the number of checks done."""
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
    cell = ((A, A + 1), (F(0), 4 * A + 4), (F(0), 8 * A + 8))
    stat = {'ok': 0, 'open': 0, 'strip': 0, 'opencells': []}
    t0 = time.time()
    tr = tree(cell, 0, MAXD, stat)
    checks = [0]
    def vwalk(nd):
        if "leaf" in nd:
            checks[0] += verify_leaf(nd)
        elif "open" not in nd and "strip" not in nd:
            vwalk(nd["lo"]); vwalk(nd["hi"])
    vwalk(tr)
    checks = checks[0]
    print(f"A={A}: leaves {leaves(tr)} open {stat['open']} strip {stat['strip']} "
          f"({time.time()-t0:.0f}s, {checks} corner checks, 0 violations)")
    for c in stat['opencells'][:4]:
        print("   open:", c)
    json.dump({"A": str(A), "MAXD": MAXD, "tree": tr,
               "stat": {'ok': stat['ok'], 'open': stat['open'], 'strip': stat['strip']},
               "checks": checks},
              open(out, "w"), default=str)
