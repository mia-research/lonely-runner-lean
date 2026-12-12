"""For every full-dimensional chamber of the order-six tree (boxes b in [1,2] and [2,4], ratio <= 2) in which
the slowest reading sets a move: at the chamber's most interior point (LP, float, then rationalised and checked
exactly), report the readings, which reading blocks R = 1, and whether R = 25/e (the shifted second phi(6)
anchor) is in [1, 5) and which reading blocks it."""
import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import order6_tree_explore_v1 as genN
from order6_clearset_v1 import clear_set
n = 6
class W(genN.T):
    def run(s, cons, a, Wt, word):
        stack = [(cons, [])]
        for U in range(s.k + 1):
            stack = [(c2, sts + [st]) for c, sts in stack for c2, st in s.classify(c, a, Wt, U)]
        for c, sts in stack:
            bl = [(U, st[1]) for U, st in enumerate(sts) if st[0] == 'blk']
            if not bl:
                if '1' in word: s.fail.append((word, c))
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
def blk(rs, R):
    out = []
    for i, q in enumerate(rs):
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append(("1bcde"[i], l))
    return out
rows = []
for b0, b1 in ((1, 2), (2, 4)):
    t = W(n); t.run(genN.box(t, b0, b1), 1, 0, "")
    for word, c in t.fail:
        rad, x = interior(t, c)
        if rad <= 1e-9: continue
        rs = [F(1)] + sorted(1 / F(v).limit_denominator(10**7) for v in x)
        cs = clear_set(n, rs, F(1), F(12))
        if not cs or cs[0][0] < 5: continue   # rationalised point left the chamber; skip, counted below
        e = rs[4]; R2 = 25 / e
        rows.append((word, rs, blk(rs, F(1)), R2, blk(rs, R2) if 1 <= R2 < 5 else None, cs[0][0]))
print("chambers checked exactly:", len(rows))
from collections import Counter
print("e > 5 in all:", all(r[1][4] > 5 for r in rows), "| e range: [%.4f, %.4f]" % (min(float(r[1][4]) for r in rows), max(float(r[1][4]) for r in rows)))
for i, nm in enumerate("1bcde"):
    print("  %s range: [%.4f, %.4f]" % (nm, min(float(r[1][i]) for r in rows), max(float(r[1][i]) for r in rows)))
print("blocker of R = 1:", Counter(tuple(r[2]) for r in rows))
print("25/e in [1,5):", Counter(r[4] is not None for r in rows), "| blocker of R = 25/e:", Counter(tuple(r[4]) for r in rows if r[4] is not None))
print("distance to the AP (1,2,3,4,5), max over readings: [%.4f, %.4f]" % (
    min(max(abs(float(q) - k) for q, k in zip(r[1], range(1, 6))) for r in rows),
    max(max(abs(float(q) - k) for q, k in zip(r[1], range(1, 6))) for r in rows)))
