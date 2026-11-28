# bandwindow_1723_constsearch_v1.py -- prototype: does each D=64 leaf box of
# tail_pilot_leaves_17_23.txt admit a CONSTANT-form window certificate (the exact
# shape Lean's Fresh.Certs.WindowCert needs)?  Complete search for the constant
# form: X must be the max-exit max_i (8 j_i + 1) / lo_i over the forced laps, so
# candidates X = (8j+1)/lo_i (all i, j) plus X = 1; laps are then forced
# (j_i = largest j with (8j_i+1) <= lo_i X) and Y is maximised as
# Y* = min_i (8 j_i + 7) / hi_i; the box is certified iff some candidate has
# 1 <= X <= Y* <= 7.  Exact Fractions throughout.  usage: [leaffile] [maxleaves]
import sys, time
from fractions import Fraction as F
from multiprocessing import Pool

def load_leaves(path):
    L = []
    for l in open(path):
        v = [int(x) for x in l.split()]
        if v:
            L.append((v[0], tuple(v[1:])))
    return L

def const_search(n, D):
    """Complete constant-form window search on the box faces lo_i = n_i/D,
    hi_i = (n_i+1)/D (i = 0..5 for rho_2..rho_7), rho_1 = 1 pinned.
    Returns the winning (X, Y, laps) with laps[0..6] (laps[0] = 0 for rho_1)
    or None."""
    lo = [F(x, D) for x in n]
    hi = [F(x + 1, D) for x in n]
    # reading 0 in the Lean Fin 7 is rho_1 = 1: lap 0, exit 1 <= X, entry Y <= 7.
    # Candidate X values: (8j+1)/lo_i with the exit inside [1,7] range reach,
    # plus X = 1.  j ranges while (8j+1) <= 7 * hi_i (else the gap start is past
    # the largest scaled reading at Y = 7 -- cannot be the max-exit of a window
    # with Y <= 7).
    xcands = {F(1)}
    for i in range(6):
        j = 0
        while (8 * j + 1) <= 7 * hi[i]:
            x = F(8 * j + 1) / lo[i]
            if x >= 1:
                xcands.add(x)
            j += 1
    best = None
    for X in sorted(xcands):
        laps = [0]
        ok = True
        ymin = F(7)  # reading 0: 1 * Y <= 8*0+7 = 7
        for i in range(6):
            t = lo[i] * X  # exit threshold
            if t < 1:
                ok = False
                break
            ji = (t - 1) // 8  # largest j with 8j+1 <= t (Fractions floor-div)
            laps.append(ji)
            y = F(8 * ji + 7) / hi[i]
            if y < ymin:
                ymin = y
        if not ok:
            continue
        if X <= ymin:  # X <= Y* and Y* <= 7 already
            # canonical: X as given, Y = ymin
            return X, ymin, laps
    return None

def work(item):
    k, (D, n) = item
    r = const_search(n, D)
    return k, r

if __name__ == '__main__':
    leaffile = sys.argv[1] if len(sys.argv) > 1 else 'tail_pilot_leaves_17_23.txt'
    maxl = int(sys.argv[2]) if len(sys.argv) > 2 else None
    t0 = time.time()
    L = load_leaves(leaffile)
    if maxl:
        L = L[:maxl]
    with Pool(6) as p:
        res = p.map(work, list(enumerate(L)), chunksize=16)
    closed = {k: r for k, r in res if r is not None}
    print('leaves %d | constant-form closed %d | open %d | %.1f s' %
          (len(L), len(closed), len(L) - len(closed), time.time() - t0))
    # which indices closed
    opn = [k for k, r in res if r is None]
    print('first 20 open indices:', opn[:20])
    if closed:
        k0 = min(closed)
        X, Y, laps = closed[k0]
        print('example leaf %d: D=%d n=%s X=%s Y=%s laps=%s' %
              (k0, L[k0][0], L[k0][1], X, Y, laps))
