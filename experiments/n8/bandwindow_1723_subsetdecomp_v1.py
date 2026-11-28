# bandwindow_1723_subsetdecomp_v1.py -- prototype: generalized split-subset
# decomposition.  At each node, split ANY subset S of {1..6} coordinates
# (children at 2D: k'_j = 2 k_j; k'_i = 2 k_i + (bit ? delta_i : 0) for i in S;
# delta'_i = delta_i for i in S, 2 delta_i otherwise).  Subsets swept by size
# 1, 2, 3, then full {1..6}, with early acceptance thresholds; memoized;
# branch-pruned by a per-leaf piece cap.  Dropped (no-sorted-point) children
# recorded.  Measures the piece histogram over all 2,539 leaves.
import sys, time, collections
from fractions import Fraction as F
from multiprocessing import Pool

W0 = 0

def load_leaves(path):
    L = []
    for l in open(path):
        v = [int(x) for x in l.split()]
        if v:
            L.append((v[0], tuple(v[1:])))
    return L

def sorted_feasible_gen(k, delta):
    x = k[1]
    for i in range(1, 7):
        if k[i] > x:
            x = k[i]
        if x > k[i] + delta[i]:
            return False
    return True

def const_search_gen(k, delta, D):
    lo = [F(k[i], D) for i in range(7)]
    hi = [F(k[i] + delta[i], D) for i in range(7)]
    xcands = {F(1)}
    for i in range(7):
        j = 0
        while (8 * j + 1) <= 7 * hi[i]:
            x = F(8 * j + 1) / lo[i]
            if x >= 1:
                xcands.add(x)
            j += 1
    for X in sorted(xcands):
        laps = []
        ok = True
        ymin = None
        for i in range(7):
            t = lo[i] * X
            if t < 1:
                ok = False
                break
            ji = (t - 1) // 8
            laps.append(ji)
            y = F(8 * ji + 7) / hi[i]
            ymin = y if ymin is None else min(ymin, y)
        if not ok:
            continue
        if X <= ymin:
            return X, ymin, laps
    return None

MAXPIECES = 32
MAXDEPTH = 512
BUDGET = 60000

class Budget(Exception):
    pass

def children_of(k, delta, S):
    """Children (and dropped-candidates) for splitting the subset S."""
    out = []
    for bits in range(1 << len(S)):
        kk = [2 * x for x in k]
        dd = [2 * x for x in delta]
        dd[0] = W0
        for m, i in enumerate(S):
            if (bits >> m) & 1:
                kk[i] = 2 * k[i] + delta[i]
            dd[i] = delta[i]
        out.append((tuple(kk), tuple(dd)))
    return out

def decomp(state, depth, dropped, memo, budget):
    D, k, delta = state
    key = (D, k, delta)
    if key in memo:
        r = memo[key]
        if r == 'IP':
            raise Budget()  # cycle guard (should not happen: children are deeper)
        if dropped is not None and r[1] is not None:
            dropped.extend(r[1])
        return r[0]
    if const_search_gen(k, delta, D) is not None:
        memo[key] = ([state], None)
        return [state]
    if 2 * D > MAXDEPTH or depth <= 0:
        memo[key] = (None, None)
        return None
    budget[0] += 1
    if budget[0] > BUDGET:
        raise Budget()
    best = None
    best_dropped = None
    subsets = [(i,) for i in range(1, 7)]
    subsets += [(i, j) for i in range(1, 7) for j in range(i + 1, 7)]
    subsets += [(i, j, m) for i in range(1, 7) for j in range(i + 1, 7)
                for m in range(j + 1, 7)]
    subsets.append((1, 2, 3, 4, 5, 6))
    thresholds = [3, 6, 10, 10 ** 9]
    done = False
    for si, Slist in enumerate([subsets[0:6], subsets[6:21], subsets[21:41],
                                subsets[41:42]]):
        for S in Slist:
            keep = []
            dr = []
            for (kk, dd) in children_of(k, delta, S):
                if sorted_feasible_gen(kk, dd):
                    keep.append((2 * D, kk, dd))
                else:
                    dr.append((2 * D, kk, dd))
            pieces_i = []
            fail = False
            for st in keep:
                dr_ch = []
                pch = decomp(st, depth - 1, dr_ch, memo, budget)
                if pch is None or (best is not None and
                                   len(pieces_i) + len(pch) >= len(best)):
                    fail = True
                    break
                pieces_i.extend(pch)
                dr.extend(dr_ch)
            if fail or len(pieces_i) >= MAXPIECES:
                continue
            if best is None or len(pieces_i) < len(best):
                best = pieces_i
                best_dropped = dr
        if best is not None and len(best) <= thresholds[si]:
            done = True
            break
    if best is None:
        memo[key] = (None, None)
        return None
    memo[key] = (best, best_dropped)
    if dropped is not None and best_dropped is not None:
        dropped.extend(best_dropped)
    return best

def work(item):
    kidx, (D, n) = item
    state = (D, (D,) + n, (W0, 1, 1, 1, 1, 1, 1))
    memo = {}
    budget = [0]
    dropped = []
    try:
        pieces = decomp(state, 12, dropped, memo, budget)
    except Budget:
        return kidx, None, None, budget[0]
    return kidx, pieces, dropped, budget[0]

if __name__ == '__main__':
    t0 = time.time()
    L = load_leaves('/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_pilot_leaves_17_23.txt')
    S = load_leaves('/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_pilot_leaves_17_23_wleaves_512.txt')
    parents = set(tuple(x // 8 for x in n) for D, n in S)
    with Pool(6) as p:
        res = p.map(work, list(enumerate(L)), chunksize=4)
    okc = 0
    fail = []
    hist = collections.Counter()
    tot = 0
    budgets = []
    for kidx, pieces, dropped, bud in res:
        budgets.append(bud)
        if pieces is None:
            fail.append(kidx)
            continue
        okc += 1
        hist[len(pieces)] += 1
        tot += len(pieces)
    print('decomposed %d/%d | pieces %d | avg %.2f | max %d | %.1f s' %
          (okc, len(L), tot, tot / max(1, okc), max(hist) if hist else 0,
           time.time() - t0))
    print('pieces-per-leaf histogram:', sorted(hist.items()))
    print('budget-capped (fail) leaves:', len(fail), fail[:10])
    print('max budget used:', max(budgets))
