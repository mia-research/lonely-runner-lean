#!/usr/bin/env python3
"""nstar6_tree_emit_v6 -- v5 + the pointwise-resistance terminal rule + deep-sibling merge (2026-12-06).

Terminal rules (in order) at each node of the bisection:
  1. CERTIFY: the box-level mixed-endpoint cap-1 window exists (as in v3/v4/v5 -- sound and
     complete for the box).  -> leaf
  2. POINTWISE-RESISTANT: the box CENTER point has no cap-1 window at all (best common window
     at the exact center point < 1/(3*c_center)).  The center is a point of the box, so the box
     contains a point NO cap-1 window can ever cover: the box cannot be partitioned into
     certifying leaves -- -> residue box ('resist').  Exact, not a heuristic.
  3. MAXD: depth cutoff -> residue box ('deep').  These are boundary-straddling slivers
     (pointwise-fine, box-level not yet resolved); a later session refines them additively by
     extending the tree at their nodes.

Deep-sibling merge: a residue node whose sibling is also a residue node is replaced by the
parent (one residue box covering both) -- applied bottom-up, also merging mixed deep/resist
sibling pairs.  Sound: the residue region only grows.

Output JSON: tree with leaf/residue/split nodes; stat has ok/resist/deep/strip; 'openlist'
is the post-merge residue boxes in DFS order (the openRes list the Lean side mirrors).
Usage: nstar6_tree_emit_v6.py A MAXD OUT.json"""
import sys, json, time
from fractions import Fraction as F

Q = F(1, 6)
RANGES = ((F(1, 6), F(5, 6)), (F(7, 6), F(11, 6)))
DRES = 12  # min depth for the pointwise-resistance terminal rule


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


def point_resistant(box3):
    """True iff the box CENTER point has no cap-1 window (exact point evaluation)."""
    a = (box3[0][0] + box3[0][1]) / 2
    b = (box3[1][0] + box3[1][1]) / 2
    c = (box3[2][0] + box3[2][1]) / 2
    target = F(1) / (3 * c)
    for lo, hi in RANGES:
        ivs = [(lo, hi)]
        for x in (a, b, c):
            arcs = mixed_components(x, x, lo, hi)
            nxt = []
            for (u0, u1) in ivs:
                for (s, e) in arcs:
                    l2, h2 = max(u0, s), min(u1, e)
                    if l2 < h2:
                        nxt.append((l2, h2))
            nxt.sort()
            mg = []
            for (u, v) in nxt:
                if mg and u <= mg[-1][1]:
                    mg[-1] = (mg[-1][0], max(mg[-1][1], v))
                else:
                    mg.append((u, v))
            ivs = mg
            if not ivs:
                break
        if ivs and max((e - s) for (s, e) in ivs) >= target:
            return False  # a cap-1 window exists at the center point
    return True


def boxstr(cell):
    return [[str(x) for x in iv] for iv in cell]


def tree(cell, dep, MAXD, stat):
    (a0, a1), (s0, s1), (t0, t1) = cell
    if t0 >= 4 * a1 + 4 * s1:
        stat['strip'] += 1
        return {"strip": boxstr(cell)}
    box3 = ((a0, a1), (a0 + s0, a1 + s1), (a0 + s0 + t0, a1 + s1 + t1))
    got = certify_box(box3)
    if got is not None:
        stat['ok'] += 1
        return {"leaf": boxstr(cell), "win": got}
    if dep >= DRES and point_resistant(box3):
        # the box CENTER point has no cap-1 window; below DRES the box keeps bisecting so the
        # resistant point is isolated into a small residue box instead of taking a whole
        # (mostly certifiable) region down with it
        stat['resist'] += 1
        return {"resist": boxstr(cell)}
    if dep >= MAXD:
        stat['deep'] += 1
        return {"deep": boxstr(cell)}
    p0, p1 = 4 * a0 + 4 * s0, 4 * a1 + 4 * s1
    if p0 > t0 and p0 < t1:
        nc = list(cell); nc[2] = (t0, p0)
        return {"split": [2, str(p0)], "lo": tree(tuple(nc), dep + 1, MAXD, stat),
                "hi": tree((cell[0], cell[1], (p0, t1)), dep + 1, MAXD, stat)}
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


def is_res(nd):
    return "resist" in nd or "deep" in nd


def merge(nd):
    """Bottom-up: a split whose two children are both residue nodes becomes one residue node."""
    if "split" not in nd:
        return nd
    lo = merge(nd["lo"]); hi = merge(nd["hi"])
    if is_res(lo) and is_res(hi):
        # the parent box: reconstruct from the children's boxes (identical except the split face)
        blo = lo["resist"] if "resist" in lo else lo["deep"]
        bhi = hi["resist"] if "resist" in hi else hi["deep"]
        i = nd["split"][0]
        box = [list(blo[0]), list(blo[1]), list(blo[2])]
        box[i] = [blo[i][0], bhi[i][1]]
        return {"deep": box}
    return {"split": nd["split"], "lo": lo, "hi": hi}


def count_kind(nd, kinds):
    if any(k in nd for k in ("leaf", "resist", "deep", "strip")):
        return 1 if any(k in nd for k in kinds) else 0
    return count_kind(nd["lo"], kinds) + count_kind(nd["hi"], kinds)


def leaves(nd):
    return count_kind(nd, ("leaf",))


def openlist(nd, out):
    """DFS order of the residue boxes (post-merge)."""
    if "resist" in nd or "deep" in nd:
        out.append(nd["resist"] if "resist" in nd else nd["deep"])
    elif "leaf" in nd or "strip" in nd:
        pass
    else:
        openlist(nd["lo"], out); openlist(nd["hi"], out)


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


def verify_res(boxstr_):
    """residue boxes: exact re-check that the box is inside the cluster region"""
    box = [(F(iv[0]), F(iv[1])) for iv in boxstr_]
    (a0, a1), (s0, s1), (t0, t1) = box
    assert a0 >= 1 and s0 >= 0 and t0 >= 0, "residue box out of band"
    return 1


if __name__ == "__main__":
    A = F(sys.argv[1]); MAXD = int(sys.argv[2]); out = sys.argv[3]
    cell = ((A, A + 1), (F(0), 4 * A + 4), (F(0), 8 * A + 8))
    stat = {'ok': 0, 'resist': 0, 'deep': 0, 'strip': 0}
    t0w = time.time()
    tr = merge(tree(cell, 0, MAXD, stat))
    # merged counts differ from the raw stat: recount
    stat_m = {'ok': count_kind(tr, ("leaf",)), 'resist': count_kind(tr, ("resist",)),
              'deep': count_kind(tr, ("deep",)), 'strip': count_kind(tr, ("strip",))}
    ol = []
    openlist(tr, ol)
    checks = [0]
    def vwalk(nd):
        if "leaf" in nd:
            checks[0] += verify_leaf(nd)
        elif "resist" in nd or "deep" in nd:
            checks[0] += verify_res(nd["resist"] if "resist" in nd else nd["deep"])
        elif "strip" not in nd:
            vwalk(nd["lo"]); vwalk(nd["hi"])
    vwalk(tr)
    print(f"A={A}: leaves {stat_m['ok']} resist {stat_m['resist']} deep {stat_m['deep']} "
          f"strip {stat_m['strip']} ({time.time()-t0w:.0f}s, {checks[0]} checks, 0 violations)", flush=True)
    json.dump({"A": str(A), "MAXD": MAXD, "tree": tr,
               "stat": stat_m, "openlist": ol, "checks": checks[0]},
              open(out, "w"), default=str)
