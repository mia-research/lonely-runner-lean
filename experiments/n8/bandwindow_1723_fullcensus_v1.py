# bandwindow_1723_fullcensus_v1.py -- decompose ALL 2,539 leaves (incl. the 20
# straddler parents) into constant-certifiable pieces; census pieces, depths and
# certificate signatures.  Also dumps the full per-leaf/per-piece certificate
# data to bandwindow_1723_certs_v1.jsonl (the landing's input).  Exact Fractions.
import json, time, collections
from fractions import Fraction as F
import importlib.util

HERE = "/Users/trentpalelei/Desktop/Math Ex/experiments/n8"

def loadmod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

cs = loadmod("bw_constsearch", HERE + "/bandwindow_1723_constsearch_v1.py")
mod2 = loadmod("bw_splitdecomp", HERE + "/bandwindow_1723_splitdecomp_v1.py")
decomp = mod2.decomp
load_leaves = mod2.load_leaves

t0 = time.time()
L = load_leaves('/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_pilot_leaves_17_23.txt')
S = load_leaves('/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_pilot_leaves_17_23_wleaves_512.txt')
straddler_parents = set(tuple(x // 8 for x in n) for D, n in S)

out = open('/Users/trentpalelei/Desktop/Math Ex/experiments/n8/bandwindow_1723_certs_v1.jsonl', 'w')
total_pieces = 0
sigs = collections.Counter()
depths = collections.Counter()
pph = collections.Counter()
nfail = 0
for k, (D, n) in enumerate(L):
    pieces = decomp(D, n, 10)
    if pieces is None:
        nfail += 1
        print('FAIL leaf', k, D, n)
        continue
    recs = []
    for (Dp, np_) in pieces:
        c = cs.const_search(np_, Dp)
        assert c is not None, (k, Dp, np_)
        X, Y, laps = c
        recs.append({
            'D': Dp, 'n': list(np_), 'X': [X.numerator, X.denominator],
            'Y': [Y.numerator, Y.denominator], 'laps': laps,
        })
        sigs[(X, Y, tuple(laps))] += 1
        depths[Dp] += 1
        total_pieces += 1
    pph[len(pieces)] += 1
    out.write(json.dumps({
        'leaf': k, 'D': D, 'n': list(n),
        'straddler_parent': n in straddler_parents,
        'pieces': recs}) + '\n')
out.close()
print('leaves %d | failed %d | total pieces %d | %.1f s' %
      (len(L), nfail, total_pieces, time.time() - t0))
print('pieces-per-leaf histogram:', sorted(pph.items()))
print('piece depth histogram:', sorted(depths.items()))
print('distinct (X,Y,laps) signatures:', len(sigs))
print('top signatures:', sigs.most_common(5))
