import sys, json
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import order6_tree_explore_v1 as genN
from order6_window_sample_v1 import land
from order6_clearset_v1 import clear_set
class W(genN.T):
    def run(s, cons, a, Wt, word):
        s.states += 1
        stack = [(cons, [])]
        for U in range(s.k + 1):
            stack = [(c2, sts + [st]) for c, sts in stack for c2, st in s.classify(c, a, Wt, U)]
        for c, sts in stack:
            bl = [(U, st[1]) for U, st in enumerate(sts) if st[0] == 'blk']
            if not bl:
                s.leaves += 1
                R = s.extreme(c, Wt, a, 0, +1)
                if R >= s.n - 1 - 1e-12: s.fail.append((word, R, c))
                continue
            s.choose(c, bl, word)
def interior(t, c):
    A = []; b = []
    for f, st in c:
        nrm = float(np.linalg.norm(f[1:])) or 1.0
        A.append(list(f[1:]) + [nrm]); b.append(-f[0])
    res = linprog(c=[0] * t.k + [-1.0], A_ub=np.array(A, float), b_ub=np.array(b, float),
                  bounds=[(0, 1)] * t.k + [(0, 1)], method="highs")
    return (-res.fun, res.x[:t.k]) if res.status == 0 else (0, None)
n = int(sys.argv[1]); b0, b1 = sys.argv[2], sys.argv[3]
t = W(n); t.run(genN.box(t, b0, b1), 1, 0, "")
full = []
for word, R, c in t.fail:
    rad, x = interior(t, c)
    if rad > 1e-9:
        # simplest rational point that stays in the chamber: shrink denominators until the exact first clear instant >= n-1
        best = None
        for den in (10, 20, 50, 100, 200, 500, 1000, 10**4, 10**6):
            rs = [F(1)] + sorted(1 / F(v).limit_denominator(den) for v in x)
            cs = clear_set(n, rs, F(1), F(n + 3))
            first = cs[0][0] if cs else None
            if first is not None and first >= n - 1:
                best = (rs, first); break
        full.append((rad, word, R, best))
full.sort(key=lambda z: -z[0])
gen = [z for z in full if '1' in z[1]]
near5 = [z for z in full if '1' not in z[1]]
print("genuine (slowest sets a move):", len(gen), "max landing", max([z[2] for z in gen], default=None),
      "| sup-only at R = n-1 (landing below n-1 inside):", len(near5))
print("genuine words:", sorted(set(z[1] for z in gen)))
print(json.dumps(dict(n=n, b=[b0, b1], states=t.states, leaves=t.leaves, fail_leaves=len(t.fail), fulldim=len(full),
                      maxR=max([z[2] for z in full], default=None))))
for rad, word, R, best in full[:6]:
    print("radius %.2e word %s tree-R %.4f simplest witness %s first clear %s" % (
        rad, word, R, [str(r) for r in best[0]] if best else None, (str(best[1]), round(float(best[1]), 4)) if best else None))
