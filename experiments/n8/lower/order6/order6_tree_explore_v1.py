"""Actual-cascade tree at order n with readings 1 < r_1 <= ... <= r_k (k = n - 2), coordinates
X_i = 1/r_i. State R = a * W, W in {1, X_1..X_k}. Reading U in the way iff (n l - 1) U < a W < (n l + 1) U;
exit (n l + 1) U; clear iff (n j + 1) U <= a W <= (n j + n - 1) U. Float LP (HiGHS) only; measurement."""
import sys, math, json
import numpy as np
from scipy.optimize import linprog
sys.setrecursionlimit(200000)
EPS = 1e-10

class T:
    def __init__(s, n):
        s.n = n; s.k = n - 2; s.D = s.k + 1  # form slots: 0 const, 1..k
        s.states = 0; s.leaves = 0; s.splits = 0; s.words = {}; s.maxR = 0.0; s.fail = []; s.maxlen = 0
    def unit(s, slot, a=1):
        f = [0] * s.D; f[slot] = a; return tuple(f)
    def feasible(s, cons):
        A = []; b = []; anys = any(st for _, st in cons)
        for f, st in cons:
            A.append(list(f[1:]) + [1.0 if st else 0.0]); b.append(-f[0])
        res = linprog(c=[0] * s.k + [-1.0], A_ub=np.array(A, float), b_ub=np.array(b, float),
                      bounds=[(0, 1)] * s.k + [(-1, 1)], method="highs")
        if res.status != 0: return False
        return (-res.fun > EPS) if anys else True
    def extreme(s, cons, W, a, U, sense):
        A = []; b = []
        for f, _ in cons:
            A.append(list(f[1:]) + [f[0]]); b.append(0.0)
        Aeq = [[0.0] * (s.k + 1)]; Aeq[0][U - 1 if U else s.k] = 1.0
        c = [0.0] * (s.k + 1); c[W - 1 if W else s.k] = -sense * a
        res = linprog(c=c, A_ub=np.array(A, float), b_ub=np.array(b, float), A_eq=np.array(Aeq),
                      b_eq=[1.0], bounds=[(0, None)] * (s.k + 1), method="highs")
        if res.status != 0: raise RuntimeError(res.message)
        return -sense * res.fun
    def classify(s, cons, a, W, U):
        n = s.n
        lo = s.extreme(cons, W, a, U, -1); hi = s.extreme(cons, W, a, U, +1)
        ths = []
        for l in range(math.floor((lo - 2) / n) - 1, math.ceil((hi + 2) / n) + 2):
            for th, kind in ((n * l - 1, 'lo'), (n * l + 1, 'hi')):
                if lo - 1e-7 <= th <= hi + 1e-7: ths.append((th, kind))
        ths.sort()
        aW = s.unit(W, a)
        sub = lambda f, g: tuple(p - q for p, q in zip(f, g)); neg = lambda f: tuple(-p for p in f)
        above = lambda th, kind: ('blk', (th + 1) // n) if kind == 'lo' else ('clr', (th - 1) // n)
        below = lambda th, kind: ('clr', (th + 1) // n - 1) if kind == 'lo' else ('blk', (th - 1) // n)
        if not ths:
            mid = (lo + hi) / 2; l = round(mid / n)
            return [(cons, ('blk', l) if n * l - 1 < mid < n * l + 1 else ('clr', math.floor((mid - 1) / n)))]
        out = []; c = cons
        for th, kind in ths:
            form = sub(aW, s.unit(U, th))
            if kind == 'lo': L = c + [(form, False)]; Rr = c + [(neg(form), True)]
            else: L = c + [(form, True)]; Rr = c + [(neg(form), False)]
            fl, fr = s.feasible(L), s.feasible(Rr)
            if fl and fr:
                s.splits += 1; out.append((L, below(th, kind))); c = Rr
            elif fl:
                out.append((c, below(th, kind))); return out
            elif not fr:
                return out
        out.append((c, above(*ths[-1])))
        return out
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
                R = s.extreme(c, W, a, 0, +1); s.maxR = max(s.maxR, R)
                if R >= s.n - 1 - 1e-12: s.fail.append(('bound', word, R))
                s.words[word] = s.words.get(word, 0) + 1
                continue
            s.choose(c, bl, word)
    def choose(s, c, cands, word):
        if len(cands) == 1:
            U, l = cands[0]; s.run(c, s.n * l + 1, U, word + "1xyzwvu"[U]); return
        (U1, l1), (U2, l2) = cands[0], cands[1]
        f = tuple(p - q for p, q in zip(s.unit(U1, s.n * l1 + 1), s.unit(U2, s.n * l2 + 1)))
        L = c + [(f, False)]; Rr = c + [(tuple(-p for p in f), False)]
        fl, fr = s.feasible(L), s.feasible(Rr)
        if fl and fr: s.splits += 1
        if fl: s.choose(L, [cands[1]] + cands[2:], word)
        if fr: s.choose(Rr, [cands[0]] + cands[2:], word)

def box(t, b0, b1, ratio=2):
    """b in [b0, b1], r_{i+1} in [r_i, ratio * r_i]."""
    from fractions import Fraction as F
    b0 = F(b0); b1 = F(b1); cons = []
    def lin(coeffs, c0):  # sum coeffs_i X_i + c0 <= 0
        import math as m
        den = m.lcm(*[F(v).denominator for v in list(coeffs) + [c0]])
        return (tuple([int(F(c0) * den)] + [int(F(v) * den) for v in coeffs]), False)
    k = t.k; e = lambda i, v: [v if j == i else 0 for j in range(k)]
    cons.append(lin(e(0, b0), -1)); cons.append(lin(e(0, -b1), 1))
    for i in range(k - 1):
        cons.append(lin([(-1 if j == i else (1 if j == i + 1 else 0)) for j in range(k)], 0))       # X_{i+1} <= X_i
        cons.append(lin([(1 if j == i else (-ratio if j == i + 1 else 0)) for j in range(k)], 0))  # X_i <= ratio X_{i+1}
    return cons

if __name__ == "__main__":
    n = int(sys.argv[1]); b0, b1 = sys.argv[2], sys.argv[3]
    t = T(n)
    t.run(box(t, b0, b1), 1, 0, "")
    print(json.dumps(dict(n=n, b=[b0, b1], states=t.states, leaves=t.leaves, splits=t.splits, words=len(t.words),
                          longest=t.maxlen, maxR=round(t.maxR, 4), nfail=len(t.fail), fails=t.fail[:2])))
