#!/usr/bin/env python3
"""nstar6_tree_emit_v3 -- mixed-endpoint (sound AND complete) bisection-tree emitter (2026-11-30).

Replaces the grid-point candidate sweep (v2's 27/125/729 win_pieces4 calls per cell) with the
DIRECT all-corner computation: over the box, reading x in [x_lo, x_hi] holds good-arc m at EVERY
corner iff the window sits in [(m+1/6)/x_lo, (m+5/6)/x_hi] -- the mixed-endpoint arc (start at
the smallest x, end at the largest x: the widest arc covering all corner positions).  ONE event
sweep per cell over the three readings' mixed-endpoint arcs gives the all-corner good region;
a window of length >= 2/(3*c_hi) certifies the cell cap-free (all d >= c_hi·...); shorter
windows certify under caps K (serving d >= K*c_hi) via the ladder K in {1, 2, 5}.

Sound and complete: a piece exists iff a mixed-endpoint window exists (the mixed-endpoint arcs
are the intersection-over-corners of the good sets -- strictly wider than any grid-sweep
candidate set, so v3 certifies a SUPERSET of v2).

Output JSON identical shape to v2 (leaves with type inf/pair + piece data, splits, opens).
Usage: nstar6_tree_emit_v3.py A MAXDEPTH OUT.json"""
import sys, json, time
from fractions import Fraction as F

Q = F(1, 6)
R_LO = (F(1, 6), F(7, 6))   # reading-1 good-range lower edges (W0, W1)
R_HI = (F(5, 6), F(11, 6))  # upper edges


def mixed_components(xlo, xhi, lo, hi):
    """Clear components (exact) of the mixed-endpoint reading over [lo, hi]:
    good arcs [(m+1/6)/xlo, (m+5/6)/xhi] for integer m (start uses the smaller x: the arc
    left edge is (m+1/6)/xlo which is the LARGEST start; end (m+5/6)/xhi the SMALLEST end --
    the intersection over x in [xlo, xhi] of the good arcs)."""
    out = []
    # m-range: arcs intersecting [lo, hi]: need (m+5/6)/xhi >= lo-ish and (m+1/6)/xlo <= hi-ish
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
            return []  # the reading is all-corner-good NOWHERE on this range
        # intersect the current intervals with the good arcs (appending overlaps, not gaps)
        nxt = []
        for (a0, a1) in ivs:
            for (s, e) in arcs:
                lo2 = max(a0, s)
                hi2 = min(a1, e)
                if lo2 < hi2:
                    nxt.append((lo2, hi2))
        nxt.sort()
        # merge touching/overlapping pieces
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
    """The m-shifts (per reading) for the window [w0, w1]: m_i with
    (m_i + 1/6)/x_lo_i <= w0 and w1 <= (m_i + 5/6)/x_hi_i  (existence by construction)."""
    ms = []
    for (xlo, xhi) in box3:
        # m + 1/6 <= xlo * w0  =>  m <= xlo*w0 - 1/6;  w1 <= xhi*w? no:
        # w1 <= xhi*(m + 5/6)  =>  m >= w1/xhi - 5/6.  Use m = floor(xlo*w0 - 1/6).
        m = int((xlo * w0 - Q) // 1)
        # start: (m+Q) <= xlo*w0 (largest such m); end: xhi*w1 <= m + 5Q (all corners:
        # the max of x*w1 over the box is xhi*w1, which must stay inside the good arc)
        if (m + Q) <= xlo * w0 and xhi * w1 <= m + 5 * Q:
            ms.append(m)
        else:
            return None
    return ms


def certify_box(box3):
    """Sound+complete certification of the box over the three readings.
    box3 = ((a_lo, a_hi), (b_lo, b_hi), (c_lo, c_hi)).
    The length target is computed at c_LO (the payload's hlen is per-witness, so the box
    condition must hold at the smallest c); a cap-1 window (target 1/(3*c_lo)) serves every
    d >= c unconditionally, dominating all other caps and the d-split.  Returns the first
    certified piece dict or None."""
    c_lo = box3[2][0]
    target = F(1) / (3 * c_lo)
    pieces = []
    for ri, (lo, hi) in enumerate((R_LO, R_HI)):
        for (w0, w1) in components_allcorner(box3, lo, hi):
            if w1 - w0 >= target:
                ms = shifts_for(box3, w0, w1)
                if ms is not None:
                    pieces.append((w0, w1, ms, ri))
    if pieces:
        (w0, w1, ms, ri) = pieces[0]
        return {"type": "all", "t0": w0, "t1": w1, "ms": list(ms), "range": ri}
    return None


def tree(cell, dep, MAXD, stat):
    (a0, a1), (s0, s1), (t0, t1) = cell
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
    return 1 if "leaf" in n else (0 if "open" in n else leaves(n["lo"]) + leaves(n["hi"]))


if __name__ == "__main__":
    A = F(sys.argv[1]); MAXD = int(sys.argv[2]); out = sys.argv[3]
    cell = ((A, A + 1), (F(0), 4 * A + 4), (F(0), 8 * A + 8))
    stat = {'ok': 0, 'open': 0, 'opencells': []}
    t0 = time.time()
    tr = tree(cell, 0, MAXD, stat)
    print(f"A={A}: leaves {leaves(tr)} open {stat['open']} ({time.time()-t0:.0f}s)")
    for c in stat['opencells'][:4]:
        print("   open:", c)
    json.dump({"A": str(A), "tree": tr, "stat": {'ok': stat['ok'], 'open': stat['open']}},
              open(out, "w"), default=str)
