"""Order six, route C: re-emit a saved tree split into subtree lemmas over several modules (parallel build).

Same proof steps as order6_c_emit_v2.py (`linarith only` on an LP-chosen certificate support, plain `linarith`
fallback).  A subtree rooted at a cascade state or a split is cut into its own lemma `tree<name>_s<k>` once it holds at least
CUT proof lines (fixed leaves plus moves); its statement carries every hypothesis in scope (positivity, domain, path splits) and concludes
`Lands 11 x y z u R` at that state.  Lemmas are binned, in post-order, into part modules
OrderSixAct<name>_P<m>N.lean of about BIN proof lines; the main module OrderSixAct<name>N.lean keeps the theorem
`tree<name>` and the top of the tree.  Lake builds independent parts in parallel.

Usage: python3 order6_c_emit_v3.py <name> <lean Spec dir> <tree json dir> [CUT] [BIN]
"""
import sys, os, json
sys.setrecursionlimit(200000)
import order6_c_gen_v1 as G
import order6_c_emit_v2 as E
U, sub, neg, HW, K = G.unit, G.sub, G.neg, G.HW, G.K

def size(node, memo, CUT=40):
    """Bottom-up greedy cut: memo[id] = residual proof lines (fixed leaves plus moves) not already inside a cut
    descendant; a state or split node is marked cut (memo['cut']) when its residual reaches CUT."""
    k = node[0]
    if k == 'state': kids, own = [node[3]], 0
    elif k == 'split': kids, own = [node[3], node[4]], 0
    elif k == 'move': kids, own = [node[4]], 1
    else: kids, own = [], 1
    r = own + sum(size(c, memo, CUT) for c in kids)
    memo.setdefault('cut', set())
    if k in ('state', 'split') and r >= CUT:
        memo['cut'].add(id(node)); memo[id(node)] = r
        return 0
    memo[id(node)] = r
    return r

def htype(kind, form, side):
    e = G.linexpr(form); r = "(%d : ℝ)" % (-form[0])
    if side == 0: return "(%s) %s %s" % (e, "<" if kind == 'lt_or_ge' else "≤", r)
    return "%s %s (%s)" % (r, "<" if kind == 'le_or_gt' else "≤", e)

class Out:
    def __init__(self, name, CUT):
        self.name = name; self.CUT = CUT; self.lemmas = []   # (lemma name, lines, states, referenced lemmas)
        self.ctr = [0]; self.nl = 0

def emit(node, out, ind, ctx, tys, aW, O, refs, memo, root=False):
    sp = " " * ind; k = node[0]
    if not root and id(node) in memo['cut']:
        if True:
            lname = "tree%s_s%d" % (O.name, O.nl); O.nl += 1
            body = []; myrefs = []
            emit(node, body, 2, ctx, tys, aW, O, myrefs, memo, root=True)
            a, W = (node[1], node[2]) if k == 'state' else aW
            params = " ".join("(%s : %s)" % (n, t) for n, t in tys)
            stmt = ("set_option maxHeartbeats 0 in\ntheorem %s (x y z u : ℝ) %s :\n    Lands 11 x y z u (%s) := by\n"
                    % (lname, params, G.term(a, W)))
            O.lemmas.append((lname, stmt + "\n".join(body), memo[id(node)], myrefs))
            refs.append(lname)
            out.append(sp + "exact %s x y z u %s" % (lname, " ".join(n for n, _ in tys)))
            return
    if k == 'state':
        emit(node[3], out, ind, ctx, tys, (node[1], node[2]), O, refs, memo)
    elif k == 'split':
        _, kind, form, L, R = node; form = tuple(form)
        n = O.ctr[0]; O.ctr[0] += 1; nm = "h%d" % n
        out.append(sp + G.split_line(kind, form).replace("h%d | h%d", "h%d | h%d" % (n, n)))
        if kind == 'le_or_gt': lf, rf = (form, False), (neg(form), True)
        elif kind == 'lt_or_ge': lf, rf = (form, True), (neg(form), False)
        else: lf, rf = (form, False), (neg(form), False)
        out.append(sp + "· -- left")
        emit(L, out, ind + 2, ctx + [(nm,) + lf], tys + [(nm, htype(kind, form, 0))], aW, O, refs, memo)
        out.append(sp + "· -- right")
        emit(R, out, ind + 2, ctx + [(nm,) + rf], tys + [(nm, htype(kind, form, 1))], aW, O, refs, memo)
    elif k == 'leaf':
        a, W = aW
        cl = " ".join("(clr %s %d %s)" % (HW[V], s[1], E.clr_args(ctx, V, s[1], a, W)) for V, s in zip(G.READ, node[1]))
        out.append(sp + "exact lands_of_fixed (fix %s) %s" % (cl, E.hyp(ctx, sub(U(W, a), U(0, G.BOUND)), True).replace("push_cast; ", "")))
    elif k == 'move':
        _, Us, l, sts, nxt = node
        a, W = aW; a2, W2 = G.NN * l + 1, Us
        args = []
        for V, s in zip(G.READ, sts):
            if s[0] == 'clr':
                args.append("(st_clr %s %d %s)" % (HW[V], s[1], E.clr_args(ctx, V, s[1], a, W)))
            else:
                args.append("(st_blk %s %d %s %s)" % (HW[V], s[1], E.blk_args(ctx, V, s[1], a, W),
                                                       E.hyp(ctx, sub(U(V, 6 * s[1] + 1), U(W2, a2)), False)))
        hit = "(hit_blk %s %d %s (by push_cast; ring))" % (HW[Us], l, E.blk_args(ctx, Us, l, a, W))
        pos = G.READ.index(Us)
        hitor = ["Or.inl", "Or.inr (Or.inl", "Or.inr (Or.inr (Or.inl", "Or.inr (Or.inr (Or.inr (Or.inl",
                 "Or.inr (Or.inr (Or.inr (Or.inr"][pos]
        closing = [")", "))", ")))", "))))", "))))"][pos]
        out.append(sp + "refine lands_of_move (R' := %s) (step %s (%s %s%s) ?_" % (G.term(a2, W2), " ".join(args), hitor, hit, closing))
        emit(nxt, out, ind, ctx, tys, aW, O, refs, memo)
    else:
        raise RuntimeError(k)

PRE = """
namespace LRC.SpecN.OrderSixActual

open ConstructionN MomentIterationN

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false
set_option linter.unusedVariables false
"""

def main():
    name, spec, jdir = sys.argv[1:4]
    CUT = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    BIN = int(sys.argv[5]) if len(sys.argv) > 5 else 160
    J = json.load(open(os.path.join(jdir, "order6_c_tree_%s_v1.json" % name)))
    cons = [(tuple(f), s) for f, s in J['cons']]
    ctx = [(HW[s], U(s, -1), True) for s in range(1, K + 1)] + [("d%d" % (i + 1), f, s) for i, (f, s) in enumerate(cons)]
    tys = [(HW[s], "0 < %s" % G.VAR[s]) for s in range(1, K + 1)] + [("d%d" % (i + 1), G.tostr(f, s)) for i, (f, s) in enumerate(cons)]
    memo = {}; size(J['tree'], memo, CUT)
    O = Out(name, CUT); top = []; toprefs = []
    emit(J['tree'], top, 2, ctx, tys, None, O, toprefs, memo, root=True)
    # bin lemmas (post-order) into parts; a lemma's own size excludes cut children
    own = {ln: s for ln, _, s, rf in O.lemmas}
    part_of = {}; parts = [[]]; acc = 0
    for ln, txt, s, rf in O.lemmas:
        if acc >= BIN: parts.append([]); acc = 0
        parts[-1].append((ln, txt, rf)); part_of[ln] = len(parts) - 1; acc += own[ln]
    mod = lambda m: "OrderSixAct%s_P%dN" % (name, m)
    written = []
    for m, P in enumerate(parts):
        deps = sorted({part_of[r] for _, _, rf in P for r in rf} - {m})
        imports = ["import LonelyRunner.LRC.Spec.OrderSixActualN"] + ["import LonelyRunner.LRC.Spec.%s" % mod(d) for d in deps]
        doc = ("/-!\n# Order six, route C: tree %s, part %d (generated by `order6_c_emit_v3.py`)\n\n"
               "Subtree lemmas of `tree%s`; see `OrderSixAct%sN.lean`.  No `sorry`, no `native_decide`, no new axioms.\n-/\n"
               % (name, m, name, name))
        body = "\n\n".join(txt for _, txt, _ in P)
        open(os.path.join(spec, mod(m) + ".lean"), "w").write("\n".join(imports) + "\n\n" + doc + PRE + "\n" + body + "\n\nend LRC.SpecN.OrderSixActual\n")
        written.append(mod(m))
    path = os.path.join(spec, "OrderSixAct%sN.lean" % name)
    src = open(path).read()
    head = src[src.index("/-!"):src.index(":= by\n") + len(":= by\n")]
    head = head.replace("Every hypothesis is discharged by `linarith`.",
                        "Every hypothesis is discharged by `linarith only` on an LP-chosen certificate support,\nwith plain `linarith` as fallback (`order6_c_emit_v3.py`); subtrees are lemmas in the part modules.")
    head = head.replace("Every hypothesis is discharged by `linarith only` on an LP-chosen certificate support\n(`order6_c_emit_v2.py`), with plain `linarith` as fallback.",
                        "Every hypothesis is discharged by `linarith only` on an LP-chosen certificate support,\nwith plain `linarith` as fallback (`order6_c_emit_v3.py`); subtrees are lemmas in the part modules.")
    pre_ns = head[:head.index("namespace")]
    after = head[head.index("set_option maxHeartbeats 0 in"):]
    topdeps = sorted({part_of[r] for r in toprefs})
    imports = ["import LonelyRunner.LRC.Spec.OrderSixActualN"] + ["import LonelyRunner.LRC.Spec.%s" % mod(d) for d in topdeps]
    open(path, "w").write("\n".join(imports) + "\n\n" + pre_ns.rstrip() + "\n" + PRE + "\n" + after + "\n".join(top) + "\n\nend LRC.SpecN.OrderSixActual\n")
    print(json.dumps(dict(name=name, lemmas=len(O.lemmas), parts=len(parts), top_refs=len(toprefs), hyp_calls=E.stats['calls'],
                          no_support=E.stats['fallback_support'], parts_lines=[sum(own[l] for l, _, _ in P) for P in parts])))

if __name__ == "__main__":
    main()
