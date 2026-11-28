# bandwindow_1723_splitdecomp_v1.py -- prototype 3: minimal axis-aligned partition
# of each D=64 leaf into constant-certifiable sub-boxes, by recursive SINGLE-
# coordinate splitting (try each coordinate, keep the best), cap pieces per leaf
# and depth.  Exact Fractions.  usage: workers [maxpieces] [maxdepth]
import sys, time, importlib.util, types
from fractions import Fraction as F
from multiprocessing import Pool

mod = types.ModuleType("cs")
exec(open("bandwindow_1723_constsearch_v1.py").read().split("if __name__")[0], mod.__dict__)
const_search = mod.const_search
load_leaves = mod.load_leaves

def sorted_feasible(n):
    x = n[0]
    for i in range(6):
        if n[i] > x:
            x = n[i]
        if x > n[i] + 1:
            return False
    return True

MAXPIECES = 24
MAXDEPTH = 512

def decomp(D, n, depth):
    """Return a list of (D, n) pieces exactly partitioning the box, each
    constant-certifiable, or None if the caps bind."""
    c = const_search(n, D)
    if c is not None:
        return [(D, n)]
    if 2 * D > MAXDEPTH or depth <= 0:
        return None
    best = None
    for i in range(6):
        lo_half = tuple(n[j] * 2 if j == i else n[j] * 2 + (0 if False else 0) for j in range(6))
        # split coordinate i: children n_j -> 2 n_j and 2 n_j + 1
        clo = tuple(2 * n[j] + (0 if j == i else 0) for j in range(6))
        chi = tuple(2 * n[j] + (1 if j == i else 0) for j in range(6))
        if not sorted_feasible(clo) or not sorted_feasible(chi):
            continue
        plo = decomp(2 * D, clo, depth - 1)
        if plo is None:
            continue
        phi = decomp(2 * D, chi, depth - 1)
        if phi is None:
            continue
        tot = plo + phi
        if best is None or len(tot) < len(best):
            best = tot
            if len(best) <= 2:
                break
    return best

def work(item):
    k, (D, n) = item
    t0 = time.time()
    pieces = decomp(D, n, 10)
    return k, pieces, time.time() - t0

if __name__ == '__main__':
    t0 = time.time()
    L = load_leaves('tail_pilot_leaves_17_23.txt')
    S = load_leaves('tail_pilot_leaves_17_23_wleaves_512.txt')
    straddler_parents = set(tuple(x // 8 for x in n) for D, n in S)
    targets = [(D, n) for (D, n) in L if n not in straddler_parents]
    print('non-straddler leaves:', len(targets), '| straddler parents:', len(straddler_parents))
    with Pool(6) as p:
        res = p.map(work, list(enumerate(targets)), chunksize=4)
    nfail = [k for k, pcs, dt in res if pcs is None]
    counts = [len(pcs) for k, pcs, dt in res if pcs is not None]
    import collections
    hist = collections.Counter()
    for c in counts:
        hist[c] += 1
    print('decomposed %d | failed %d | total pieces %d | %.1f s' %
          (len(counts), len(nfail), sum(counts), time.time() - t0))
    print('piece-count histogram:', sorted(hist.items()))
    print('slowest leaves:', sorted(((dt, k) for k, pcs, dt in res), reverse=True)[:5])
    if nfail:
        print('failed:', nfail[:10])
        for k in nfail[:3]:
            print('  ', targets[k])
