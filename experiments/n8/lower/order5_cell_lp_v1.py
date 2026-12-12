"""Order 5: supremum of the landing R* over each cascade cell (exploratory LP; floats).

A cell is fixed by the trace at a sample triple: at every visited instant R_i, the lap index of every
reading (in the way, lap j: 5j-1 < y R_i < 5j+1; or clear in [5j+1, 5j+4]) and the setter. With
R_0 = 1 and R_i = (5k+1)/x for the setter x of move i, every condition is homogeneous linear in
(1, b, c, d) after multiplying by x > 0; the setter rule (largest exit) is linear too. The landing is
(5k+1)/x_last, so its supremum over the cell's closure is (5k+1)/min x_last: an LP.
Cells are taken from the strict samples of order5_grammar_v1.py."""
from fractions import Fraction as F
import math, collections
import numpy as np
from scipy.optimize import linprog
from order5_word_map_v1 import cascade
from order5_grammar_v1 import samples

IDX = {"a": None, "b": 0, "c": 1, "d": 2}


def trace(b, c, d):
    named = [("a", F(1)), ("b", b), ("c", c), ("d", d)]
    R = F(1)
    num, setter = 1, None        # R = num / value(setter); setter None means R = 1
    steps = []
    while True:
        st = []
        best = None
        for name, x in named:
            y = R * x
            k = round(y / 5)
            if abs(y - 5 * k) < 1:
                st.append((name, "in", k))
                e = F(5 * k + 1) / x
                if best is None or e > best[0] or (e == best[0] and x > best[3]):
                    best = (e, name, k, x)
            else:
                j = math.floor((y - 1) / 5)
                st.append((name, "cl", j))
        steps.append((num, setter, st, best[1] if best else None))
        if best is None:
            return steps
        R, num, setter = best[0], 5 * best[2] + 1, best[1]


def vec(name, coef):
    v = np.zeros(3); c0 = 0.0
    if name == "a":
        c0 = coef
    else:
        v[IDX[name]] = coef
    return v, c0


def lp(steps):
    A, ub = [], []   # A x <= ub, x = (b, c, d)

    def le(lhs, rhs):  # lhs, rhs: lists of (name, coef); sum lhs <= sum rhs
        v = np.zeros(3); c0 = 0.0
        for n, cf in lhs:
            vv, cc = vec(n, cf); v += vv; c0 += cc
        for n, cf in rhs:
            vv, cc = vec(n, -cf); v += vv; c0 += cc
        A.append(v); ub.append(-c0)

    le([("a", 1)], [("b", 1)]); le([("b", 1)], [("c", 1)]); le([("c", 1)], [("d", 1)])
    for num, setter, st, nxt in steps:
        den = setter if setter else "a"       # R = num / den
        for name, kind, j in st:
            # y R compared with m  <=>  num * y  vs  m * den
            lo, hi = (5 * j - 1, 5 * j + 1) if kind == "in" else (5 * j + 1, 5 * j + 4)
            le([(den, lo)], [(name, num)]); le([(name, num)], [(den, hi)])
        if nxt:
            kx = [j for n, kd, j in st if n == nxt][0]
            for name, kind, j in st:
                if kind == "in" and name != nxt:   # (5kx+1)/nxt >= (5j+1)/name
                    le([(nxt, 5 * j + 1)], [(name, 5 * kx + 1)])
    last = steps[-1][1]
    if last is None:
        return 1.0
    num = steps[-1][0]
    cobj = np.zeros(3); cobj[IDX[last]] = 1.0 if last != "a" else 0.0
    res = linprog(cobj, A_ub=np.array(A), b_ub=np.array(ub), bounds=[(1, None)] * 3, method="highs")
    if res.status != 0:
        return None
    return num / res.fun, res.x


cells = {}
for b, c, d in samples():
    st = trace(b, c, d)
    key = tuple((s[1], tuple(x[1:] for x in s[2])) for s in st)
    if key not in cells:
        cells[key] = st
out = []
for key, st in cells.items():
    r = lp(st)
    word = "".join(s[1] for s in st[1:]) or "-"
    laps = tuple(s[0] for s in st[1:])
    if isinstance(r, tuple):
        out.append((r[0], word, laps, r[1]))
out.sort(key=lambda x: -x[0])
print(f"cells: {len(cells)}")
for R, w, laps, x in out[:25]:
    print(f"  sup R* = {R:.6f}  word {w:8s} exits(num) {laps}  argmax b,c,d = {np.round(x, 5)}")

bys = {}
for R, w, laps, x in out:
    sd = len(set(w)) if w != "-" else 0
    if R > bys.get(sd, (0,))[0]:
        bys[sd] = (R, w, laps)
print("largest supremum by number of distinct setters (floats):")
for sd in sorted(bys):
    print(f"  {sd}: {bys[sd][0]:.6f} word {bys[sd][1]} exits(num) {bys[sd][2]}  (3/2)^s = {1.5 ** sd:.6f}")
