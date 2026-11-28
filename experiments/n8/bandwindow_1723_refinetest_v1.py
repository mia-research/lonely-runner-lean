# bandwindow_1723_refinetest_v1.py -- prototype 2: refine the non-straddler leaves
# with the COMPLETE constant-form search as the certifier, cap D = 512, and measure
# per-leaf sub-box counts / depth distribution.  Exact Fractions.  usage: [workers]
import sys, time, json
from fractions import Fraction as F
from multiprocessing import Pool
import importlib.util

spec = importlib.util.spec_from_file_location("cs", "bandwindow_1723_constsearch_v1.py")
cs = importlib.util.module_from_spec(spec)
# avoid running the __main__ block
import types
cs_cs = types.ModuleType("cs")
exec(open("bandwindow_1723_constsearch_v1.py").read().split("if __name__")[0], cs_cs.__dict__)

const_search = cs_cs.const_search
load_leaves = cs_cs.load_leaves

def sorted_feasible(n):
    x = n[0]
    for i in range(6):
        if n[i] > x:
            x = n[i]
        if x > n[i] + 1:
            return False
    return True

def refine(D, n, Dmax, stats, tree):
    stats['nodes'] += 1
    c = const_search(n, D)
    if c is not None:
        stats['cert'][D] = stats['cert'].get(D, 0) + 1
        tree.append((D, n, c))
        return True
    if D >= Dmax:
        stats['leaves'].append((D, n))
        return False
    any_ok = True
    for m in range(64):
        ch = tuple(2 * n[i] + ((m >> i) & 1) for i in range(6))
        if sorted_feasible(ch):
            if not refine(2 * D, ch, Dmax, stats, tree):
                any_ok = False
    return any_ok

def work(item):
    k, (D, n) = item
    stats = {'nodes': 0, 'cert': {}, 'leaves': []}
    tree = []
    ok = refine(D, n, 512, stats, tree)
    return k, ok, stats, tree

if __name__ == '__main__':
    t0 = time.time()
    L = load_leaves('tail_pilot_leaves_17_23.txt')
    S = load_leaves('tail_pilot_leaves_17_23_wleaves_512.txt')
    sset = set(S)
    lset = set(L)
    print('leaves %d straddlers %d subset %s' % (len(L), len(S), sset <= lset))
    targets = [(D, n) for (D, n) in L if (D, n) not in sset]
    print('non-straddler leaves (the 2,030 target):', len(targets))
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 6) as p:
        res = p.map(work, list(enumerate(targets)), chunksize=8)
    nfail = [k for k, ok, s, t in res if not ok]
    allcert = {}
    tot_sub = 0
    per_leaf_counts = []
    for k, ok, s, t in res:
        tot_sub += len(t)
        per_leaf_counts.append(len(t))
        for d, v in s['cert'].items():
            allcert[d] = allcert.get(d, 0) + v
    print('closed %d / %d | failed %d | total sub-boxes %d | avg %.1f | max %d' %
          (len(res) - len(nfail), len(res), len(nfail), tot_sub,
           tot_sub / max(1, len(res)), max(per_leaf_counts)))
    print('certified by depth:', sorted(allcert.items()))
    import collections
    hist = collections.Counter()
    for c in per_leaf_counts:
        b = 1 if c == 1 else (2 if c <= 2 else (4 if c <= 4 else (8 if c <= 8 else
            (16 if c <= 16 else (32 if c <= 32 else (64 if c <= 64 else 128))))))
        hist[b] += 1
    print('per-leaf sub-box histogram (<=k):', sorted(hist.items()))
    print('%.1f s' % (time.time() - t0))
    if nfail:
        print('FAILED leaf indices (targets):', nfail[:10])
        for k in nfail[:5]:
            print('  ', targets[k])
