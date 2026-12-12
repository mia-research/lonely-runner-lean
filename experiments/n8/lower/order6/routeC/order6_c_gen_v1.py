"""Order six, route C: build the actual-cascade tree on a speed polytope and emit Lean.
Adapted from experiments/n8/lower/order5_routeC/order5_c_gen_v1.py (log E1065) to order six.

Coordinates x = 1/b, y = 1/c, z = 1/d, u = 1/e. A state is R = a * W, W in {1, x, y, z, u}. At each state
the five readings are classified (in the order 1, x, y, z, u) by the exact linear tests
  in the way at l :  (6l - 1) U < a W < (6l + 1) U          clear at j : (6j+1) U <= a W <= (6j+5) U
splitting with le_or_lt / lt_or_le, so walls are kept. Readings in the way exit at (5l + 1) U; the
largest exit is chosen by le_total comparisons (ties are harmless: the move is the maximum). When no
reading is in the way the state is fixed (a leaf; R < BOUND is checked). Float LP (HiGHS) proposes which
branches are empty; Lean re-proves every consequence by linarith, so a wrong prune fails the build.
"""
import sys, json, math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

sys.setrecursionlimit(200000)
EPS = 1e-10
NN = 6          # the order
K = 4           # coordinates
BOUND = 11      # landing bound checked at leaves

def unit(slot, a=1):
    f = [0] * (K + 1); f[slot] = a; return tuple(f)
def sub(f, g): return tuple(p - q for p, q in zip(f, g))
def neg(f): return tuple(-p for p in f)

def feasible(cons):
    A = []; b = []
    anystrict = any(s for _, s in cons)
    for f, s in cons:
        A.append(list(f[1:]) + [1.0 if s else 0.0]); b.append(-f[0])
    res = linprog(c=[0] * K + [-1.0], A_ub=np.array(A, float), b_ub=np.array(b, float),
                  bounds=[(0, 1)] * K + [(-1, 1)], method="highs")
    if res.status != 0:
        return False
    return (-res.fun > EPS) if anystrict else True

def extreme(cons, W, a, U, sense):
    A = []; b = []
    for f, _ in cons:
        A.append(list(f[1:]) + [f[0]]); b.append(0.0)
    Aeq = [[0.0] * (K + 1)]; Aeq[0][U - 1 if U else K] = 1.0
    c = [0.0] * (K + 1); c[W - 1 if W else K] = -sense * a
    res = linprog(c=c, A_ub=np.array(A, float), b_ub=np.array(b, float), A_eq=np.array(Aeq),
                  b_eq=[1.0], bounds=[(0, None)] * (K + 1), method="highs")
    if res.status != 0:
        raise RuntimeError(res.message)
    return -sense * res.fun

READ = [0, 1, 2, 3, 4]
NAME = ["1", "x", "y", "z", "u"]

class Stats:
    def __init__(self):
        self.states = 0; self.leaves = 0; self.splits = 0; self.words = {}; self.maxR = 0.0
        self.fail = []; self.maxlen = 0

def classify(cons, a, W, U):
    """List of (extra constraints as split decisions, status). A decision is (kind, form, side)."""
    lo = extreme(cons, W, a, U, -1); hi = extreme(cons, W, a, U, +1)
    ths = []
    for l in range(math.floor((lo - 2) / NN) - 1, math.ceil((hi + 2) / NN) + 2):
        for th, kind in ((NN * l - 1, 'lo'), (NN * l + 1, 'hi')):
            if lo - 1e-7 <= th <= hi + 1e-7:
                ths.append((th, kind))
    ths.sort()
    aW = unit(W, a)
    out = []
    def above(i):  # status of the region just above threshold i
        th, kind = ths[i]
        return ('blk', (th + 1) // NN) if kind == 'lo' else ('clr', (th - 1) // NN)
    def below(i):
        th, kind = ths[i]
        return ('clr', (th + 1) // NN - 1) if kind == 'lo' else ('blk', (th - 1) // NN)
    if not ths:
        mid = (lo + hi) / 2
        l = round(mid / NN)
        st = ('blk', l) if NN * l - 1 < mid < NN * l + 1 else ('clr', math.floor((mid - 1) / NN))
        return [([], cons, st)]
    path = []; c = cons
    for i, (th, kind) in enumerate(ths):
        form = sub(aW, unit(U, th))   # aW - th U
        if kind == 'lo':   # le_or_lt: left aW <= thU, right thU < aW
            L = c + [(form, False)]; Rr = c + [(neg(form), True)]; k = 'le_or_gt'
        else:              # lt_or_le: left aW < thU, right thU <= aW
            L = c + [(form, True)]; Rr = c + [(neg(form), False)]; k = 'lt_or_ge'
        fl, fr = feasible(L), feasible(Rr)
        if fl and fr:
            out.append((path + [(k, form, 0)], L, below(i)))
            path = path + [(k, form, 1)]; c = Rr
        elif fl:
            out.append((path, L if False else c, below(i)))
            return out
        elif fr:
            pass  # stay on the right without a split
        else:
            return out
    out.append((path, c, above(len(ths) - 1)))
    return out

def build_state(cons, a, W, word, st):
    st.states += 1
    st.maxlen = max(st.maxlen, len(word))
    if len(word) > 80:
        st.fail.append(('long', word)); return ('fail',)
    return ('state', a, W, build_read(cons, a, W, 0, [], word, st))

def nest(decisions, leaf):
    """Turn a linear decision path into a nested split structure ending in leaf (for one piece)."""
    return decisions, leaf

def build_read(cons, a, W, i, sts, word, st):
    if i == K + 1:
        blockers = [(U, s[1]) for U, s in zip(READ, sts) if s[0] == 'blk']
        if not blockers:
            st.leaves += 1
            R = extreme(cons, W, a, 0, +1)
            st.maxR = max(st.maxR, R)
            if R >= BOUND - 1e-12:
                st.fail.append(('bound', word, R))
            st.words[word] = st.words.get(word, 0) + 1
            return ('leaf', sts)
        return build_choose(cons, a, W, blockers, sts, word, st)
    U = READ[i]
    pieces = classify(cons, a, W, U)
    # pieces share a chain of splits: piece k has decisions path_k; build a binary tree
    return chain(pieces, 0, lambda c2, s: build_read(c2, a, W, i + 1, sts + [s], word, st), st)

def chain(pieces, depth, cont, st):
    """pieces: list of (decisions, cons, status) along a left-spine chain. Build split tree."""
    if len(pieces) == 1 and len(pieces[0][0]) == depth:
        _, c, s = pieces[0]
        return cont(c, s)
    # the split at this depth is decisions[depth] of the first piece
    k, form, _ = pieces[0][0][depth]
    st.splits += 1
    left = [p for p in pieces if len(p[0]) > depth and p[0][depth][2] == 0]
    right = [p for p in pieces if len(p[0]) > depth and p[0][depth][2] == 1] + \
            [p for p in pieces if len(p[0]) == depth + 1 and False]
    right = [p for p in pieces if not (len(p[0]) > depth and p[0][depth][2] == 0)]
    return ('split', k, form, chain(left, depth + 1, cont, st), chain(right, depth + 1, cont, st))

def build_choose(cons, a, W, cands, sts, word, st):
    if len(cands) == 1:
        U, l = cands[0]
        nxt = build_state(cons, NN * l + 1, U, word + NAME[U], st)
        return ('move', U, l, sts, nxt)
    (U1, l1), (U2, l2) = cands[0], cands[1]
    f = sub(unit(U1, NN * l1 + 1), unit(U2, NN * l2 + 1))  # e1 - e2
    L = cons + [(f, False)]; Rr = cons + [(neg(f), False)]
    fl, fr = feasible(L), feasible(Rr)
    if fl and fr:
        st.splits += 1
        return ('split', 'le_total', f,
                build_choose(L, a, W, [cands[1]] + cands[2:], sts, word, st),
                build_choose(Rr, a, W, [cands[0]] + cands[2:], sts, word, st))
    if fl:
        return build_choose(L, a, W, [cands[1]] + cands[2:], sts, word, st)
    return build_choose(Rr, a, W, [cands[0]] + cands[2:], sts, word, st)

# ---------------- Lean emission ----------------
VAR = ["", "x", "y", "z", "u"]
HW = ["one_pos", "hx", "hy", "hz", "hu"]

def term(a, W):
    return "(%d : ℝ)" % a if W == 0 else "(%d : ℝ) * %s" % (a, VAR[W])

def linexpr(form):
    parts = []
    for s in range(1, K + 1):
        if form[s] != 0:
            parts.append("(%d) * %s" % (form[s], VAR[s]))
    return " + ".join(parts) if parts else "(0 : ℝ)"

def split_line(k, form):
    e = linexpr(form); r = "(%d : ℝ)" % (-form[0])
    return "rcases %s (%s) %s with h%%d | h%%d" % (k, e, r)

HYP = "(by push_cast; linarith)"

def stat_term(U, s, Rnext, setter):
    if s[0] == 'clr':
        return "(st_clr %s %d %s %s)" % (HW[U], s[1], HYP, HYP)
    return "(st_blk %s %d %s %s %s)" % (HW[U], s[1], HYP, HYP, HYP)

def emit(node, out, ind, ctr):
    sp = " " * ind
    k = node[0]
    if k == 'state':
        emit(node[3], out, ind, ctr)
    elif k == 'split':
        _, kind, form, L, R = node
        n = ctr[0]; ctr[0] += 1
        out.append(sp + split_line(kind, form).replace("h%d | h%d", "h%d | h%d" % (n, n)))
        out.append(sp + "· " + "-- left"); emit(L, out, ind + 2, ctr)
        out.append(sp + "· " + "-- right"); emit(R, out, ind + 2, ctr)
    elif k == 'leaf':
        sts = node[1]
        cl = " ".join("(clr %s %d %s %s)" % (HW[U], s[1], HYP, HYP) for U, s in zip(READ, sts))
        out.append(sp + "exact lands_of_fixed (fix %s) (by linarith)" % cl)
    elif k == 'move':
        _, U, l, sts, nxt = node
        a2, W2 = NN * l + 1, U
        Rn = term(a2, W2)
        args = []
        for V, s in zip(READ, sts):
            args.append(stat_term(V, s, Rn, V == U))
        hit = "(hit_blk %s %d %s %s (by push_cast; ring))" % (HW[U], l, HYP, HYP)
        pos = READ.index(U)
        hitor = ["Or.inl", "Or.inr (Or.inl", "Or.inr (Or.inr (Or.inl", "Or.inr (Or.inr (Or.inr (Or.inl",
                 "Or.inr (Or.inr (Or.inr (Or.inr"][pos]
        closing = [")", "))", ")))", "))))", "))))"][pos]
        hitterm = "(%s %s%s" % (hitor, hit, closing)
        out.append(sp + "refine lands_of_move (R' := %s) (step %s %s) ?_" % (Rn, " ".join(args), hitterm))
        emit(nxt, out, ind, ctr)
    else:
        raise RuntimeError("cannot emit %s" % (k,))

def walk(node, f):
    f(node)
    k = node[0]
    if k == 'state': walk(node[3], f)
    elif k == 'split': walk(node[3], f); walk(node[4], f)
    elif k == 'move': walk(node[4], f)

def tostr(form, strict):
    e = linexpr(form); r = "(%d : ℝ)" % (-form[0])
    return "%s %s %s" % (e, "<" if strict else "≤", r)
