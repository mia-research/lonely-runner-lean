"""Order six, route C: re-emit a saved tree (order6_c_tree_<name>_v1.json) with `linarith only [...]`.

v1 discharged every side condition with plain `linarith`, which searches the whole context (domain bounds plus
every split hypothesis on the path).  Here a float LP (HiGHS) finds a Farkas certificate for each linear side
condition from the hypotheses in scope, and only its support is passed: `first | linarith only [..] | linarith`.
The fallback keeps the module correct if the float support is ever short; Lean re-checks every step exactly.

Usage: python3 order6_c_emit_v2.py <name> <lean Spec dir> <tree json dir>
"""
import sys, os, json
import numpy as np
from scipy.optimize import linprog
sys.setrecursionlimit(200000)
import order6_c_gen_v1 as G
K = G.K
stats = dict(calls=0, fallback_support=0)

def support(ctx, g, strict):
    """ctx: list of (name, form, strict) meaning form <= 0 (< 0); goal g <= 0 (< 0). Return names in a certificate."""
    stats['calls'] += 1
    m = len(ctx)
    # variables: lambda_1..m >= 0, t in [0,1]. Coefficients: sum lam f_i[1:] = g[1:].
    # slack: S = sum lam f_i0 - g0 >= 0 (g <= sum lam f pointwise); strict goal: t <= S + sum_{strict} lam_i.
    Aeq = np.zeros((K, m + 1)); beq = np.array([float(g[s]) for s in range(1, K + 1)])
    for i, (_, f, _) in enumerate(ctx):
        for s in range(1, K + 1): Aeq[s - 1, i] = f[s]
    Aub = []; bub = []
    Aub.append([-float(f[0]) for _, f, _ in ctx] + [0.0]); bub.append(-float(g[0]))          # S >= 0
    if strict:
        Aub.append([-float(f[0]) - (1.0 if st else 0.0) for _, f, st in ctx] + [1.0]); bub.append(-float(g[0]))
    c = [1e-3] * m + [-1.0 if strict else 0.0]
    res = linprog(c=c, A_ub=np.array(Aub), b_ub=np.array(bub), A_eq=Aeq, b_eq=beq,
                  bounds=[(0, None)] * m + [(0, 1)], method="highs")
    if res.status != 0 or (strict and res.x[-1] < 1e-9):
        stats['fallback_support'] += 1
        return None
    return [ctx[i][0] for i in range(m) if res.x[i] > 1e-10]

def hyp(ctx, g, strict):
    names = support(ctx, g, strict)
    if names is None: return "(by push_cast; linarith)"
    return "(by push_cast; first | linarith only [%s] | linarith)" % ", ".join(names)

U = G.unit; sub = G.sub; neg = G.neg
HW = G.HW

def clr_args(ctx, V, j, a, W):
    w = lambda k: U(V, k)
    return hyp(ctx, sub(w(6 * j + 1), U(W, a)), False) + " " + hyp(ctx, sub(U(W, a), w(6 * j + 5)), False)

def blk_args(ctx, V, l, a, W):
    w = lambda k: U(V, k)
    return hyp(ctx, sub(w(6 * l - 1), U(W, a)), True) + " " + hyp(ctx, sub(U(W, a), w(6 * l + 1)), True)

def emit(node, out, ind, ctr, ctx, aW):
    sp = " " * ind; k = node[0]
    if k == 'state':
        emit(node[3], out, ind, ctr, ctx, (node[1], node[2]))
    elif k == 'split':
        _, kind, form, L, R = node; form = tuple(form)
        n = ctr[0]; ctr[0] += 1
        out.append(sp + G.split_line(kind, form).replace("h%d | h%d", "h%d | h%d" % (n, n)))
        nm = "h%d" % n
        if kind == 'le_or_gt': lf, rf = (form, False), (neg(form), True)
        elif kind == 'lt_or_ge': lf, rf = (form, True), (neg(form), False)
        else: lf, rf = (form, False), (neg(form), False)
        out.append(sp + "· -- left"); emit(L, out, ind + 2, ctr, ctx + [(nm,) + lf], aW)
        out.append(sp + "· -- right"); emit(R, out, ind + 2, ctr, ctx + [(nm,) + rf], aW)
    elif k == 'leaf':
        a, W = aW
        cl = " ".join("(clr %s %d %s)" % (HW[V], s[1], clr_args(ctx, V, s[1], a, W)) for V, s in zip(G.READ, node[1]))
        out.append(sp + "exact lands_of_fixed (fix %s) %s" % (cl, hyp(ctx, sub(U(W, a), U(0, G.BOUND)), True).replace("push_cast; ", "")))
    elif k == 'move':
        _, Us, l, sts, nxt = node
        a, W = aW; a2, W2 = G.NN * l + 1, Us
        args = []
        for V, s in zip(G.READ, sts):
            if s[0] == 'clr':
                args.append("(st_clr %s %d %s)" % (HW[V], s[1], clr_args(ctx, V, s[1], a, W)))
            else:
                args.append("(st_blk %s %d %s %s)" % (HW[V], s[1], blk_args(ctx, V, s[1], a, W),
                                                       hyp(ctx, sub(U(V, 6 * s[1] + 1), U(W2, a2)), False)))
        hit = "(hit_blk %s %d %s (by push_cast; ring))" % (HW[Us], l, blk_args(ctx, Us, l, a, W))
        pos = G.READ.index(Us)
        hitor = ["Or.inl", "Or.inr (Or.inl", "Or.inr (Or.inr (Or.inl", "Or.inr (Or.inr (Or.inr (Or.inl",
                 "Or.inr (Or.inr (Or.inr (Or.inr"][pos]
        closing = [")", "))", ")))", "))))", "))))"][pos]
        out.append(sp + "refine lands_of_move (R' := %s) (step %s (%s %s%s) ?_" % (G.term(a2, W2), " ".join(args), hitor, hit, closing))
        emit(nxt, out, ind, ctr, ctx, aW)
    else:
        raise RuntimeError(k)

def main():
    name, spec, jdir = sys.argv[1:4]
    J = json.load(open(os.path.join(jdir, "order6_c_tree_%s_v1.json" % name)))
    cons = [(tuple(f), s) for f, s in J['cons']]
    ctx = [(HW[s], U(s, -1), True) for s in range(1, K + 1)] + [("d%d" % (i + 1), f, s) for i, (f, s) in enumerate(cons)]
    out = []; emit(J['tree'], out, 2, [0], ctx, None)
    path = os.path.join(spec, "OrderSixAct%sN.lean" % name)
    src = open(path).read()
    head = src[:src.index(":= by\n") + len(":= by\n")]
    head = head.replace("Every hypothesis is discharged by `linarith`.",
                        "Every hypothesis is discharged by `linarith only` on an LP-chosen certificate support\n(`order6_c_emit_v2.py`), with plain `linarith` as fallback.")
    open(path, "w").write(head + "\n".join(out) + "\n\nend LRC.SpecN.OrderSixActual\n")
    print(name, stats)

if __name__ == "__main__":
    main()
