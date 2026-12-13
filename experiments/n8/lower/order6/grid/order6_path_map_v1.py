"""Order six: map every cascade path (word chamber) in a box and find the largest landing, then
certify it exactly.  Uses the actual-cascade tree of ../order6_tree_explore_v1.py (exact chamber
splitting by float LP, HiGHS): box b in [b0, b1], consecutive reading ratios <= ratio, all words.
For the leaf with the largest float landing: take its Chebyshev-type interior point (maximal common
slack), rationalise the readings, recompute the word and landing exactly, and certify the chamber's
supremum with lap_chamber_lp_v1.certify (exact LP dual check).  Usage: b0 b1 ratio"""
import sys, json, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, "..")
from order6_tree_explore_v1 import T, box
from lap_chamber_lp_v1 import certify, trace

class Map(T):
    def __init__(s, n):
        super().__init__(n); s.best = (0.0, None, None); s.hist = {}
    def run(s, cons, a, W, word):
        s.states += 1; s.maxlen = max(s.maxlen, len(word))
        if len(word) > 60: s.fail.append(('long', word)); return
        stack = [(cons, [])]
        for U in range(s.k + 1):
            stack = [(c2, sts + [st]) for c, sts in stack for c2, st in s.classify(c, a, W, U)]
        for c, sts in stack:
            bl = [(U, st[1]) for U, st in enumerate(sts) if st[0] == 'blk']
            if not bl:
                s.leaves += 1
                R = s.extreme(c, W, a, 0, +1)
                key = int(R)
                s.hist[key] = s.hist.get(key, 0) + 1
                if R > s.best[0]: s.best = (R, c, word)
                continue
            s.choose(c, bl, word)

def interior(t, cons):
    A = []; b = []
    for f, st in cons:
        A.append(list(f[1:]) + [1.0]); b.append(-f[0])
    res = linprog(c=[0] * t.k + [-1.0], A_ub=np.array(A, float), b_ub=np.array(b, float),
                  bounds=[(0, 1)] * t.k + [(-1, 1)], method="highs")
    return res.x[:t.k], -res.fun

if __name__ == "__main__":
    b0, b1, ratio = sys.argv[1], sys.argv[2], float(sys.argv[3])
    t0 = time.time(); t = Map(6)
    t.run(box(t, b0, b1, ratio), 1, 0, "")
    R, cons, word = t.best
    X, slack = interior(t, cons)
    r = [F(1)] + sorted(F(1 / x).limit_denominator(10**6) for x in X)
    Rx, w, _ = trace(r, 6)
    cert = certify(r, 6)
    out = dict(b=[b0, b1], ratio=ratio, states=t.states, leaves=t.leaves, words=len(t.words) if t.words else None,
               longest=t.maxlen, seconds=round(time.time() - t0, 1), landing_hist={str(k): v for k, v in sorted(t.hist.items())},
               best_float=R, best_word=word, interior_slack=slack, interior_readings=[str(v) for v in r],
               exact_landing=str(Rx), exact_moves=len(w),
               certified_sup=(str(cert[1]) if cert else None), certified_sup_float=(float(cert[1]) if cert else None))
    print(json.dumps(out))
