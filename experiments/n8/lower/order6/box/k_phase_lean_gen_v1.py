"""Generate Lean for the k-phase lemma (E1100) from k_phase_twosat_v1_<CASE>.json (leaves = v5 rectangles with
anchor K, candidates n_a, and 2-SAT refutation blocks).  Emits KPhase<CASE>_<i>.lean (leaf lemmas) and
KPhase<CASE>N.lean (the (w, c) tree with gate-skipped nodes, theorem kPhase_<CASE>).
Usage: python3 k_phase_lean_gen_v1.py CASE OUTDIR"""
from fractions import Fraction as F
from math import floor
from itertools import product
import json, sys, os
R = F(1, 8); Q = F(1, 4); CHUNK = 4
CASES = {"G6P": (2, (-Q, F(0)), (F(1), F(9, 4)), (F(2), F(13, 4))), "G6Q": (2, (F(0), Q), (F(3, 4), F(2)), (F(7, 4), F(3))),
         "G7P": (3, (-Q, F(0)), (F(3, 4), F(2)), (F(1), F(9, 4))), "G7Q": (3, (F(0), Q), (F(1), F(9, 4)), (F(3, 4), F(2))),
         "G8P": (4, (-Q, F(0)), (F(7, 4), F(3)), (F(3, 4), F(2))), "G8Q": (4, (F(0), Q), (F(2), F(13, 4)), (F(1), F(9, 4)))}
case, outdir = sys.argv[1], sys.argv[2]
k0, cr, R1, R2 = CASES[case]
data = json.load(open("k_phase_twosat_v1_%s.json" % case))
def L(x):
    x = F(x); return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"(({x.numerator} : ℝ) / {x.denominator})"
def leaf(name, lf):
    w0, w1, c0, c1 = map(F, lf["rect"]); K = lf["k"]; ns = [F(x) for x in lf["ns"]]; q = len(ns)
    assert all(ns[i] < ns[i + 1] for i in range(q - 1))
    KC = f"(({K} : ℝ) + c)"
    B1 = lambda a: f"Blk wy₁ y₁ w {KC} {L(ns[a])}"
    B2 = lambda a: f"Blk wy₂ y₂ w {KC} {L(ns[a])}"
    RH = f"(hw0 : {L(w0)} ≤ w) (hw1 : w ≤ {L(w1)}) (hc0 : {L(c0)} ≤ c) (hc1 : c ≤ {L(c1)})"
    out = []
    corners = [(w, c) for w in (w0, w1) for c in (c0, c1)]
    # core lemmas
    for a, n in enumerate(ns):
        out.append(f"theorem {name}_g{a} (w c : ℝ) {RH} : CoreGood {k0} w c (({L(n)} - w) / {KC}) := by")
        out.append(f"  have hkc : (0 : ℝ) < {KC} := by linarith only [hc0]")
        out.append(f"  refine ⟨div_nonneg (by linarith only [hw1]) hkc.le, by rw [div_le_iff₀ hkc]; linarith only [hw0, hc0], ?_⟩")
        out.append(f"  intro k hk1 hk2; interval_cases k")
        for k2 in range(k0, k0 + 4):
            ph = [w + (k2 + c) * (n - w) / (K + c) for w, c in corners]
            m = floor(min(ph)); assert m + R <= min(ph) and max(ph) <= m + 1 - R
            out.append(f"  · exact clear_phase ({m}) hkc rfl (by push_cast; linarith only [hw0, hw1, hc0, hc1]) (by push_cast; linarith only [hw0, hw1, hc0, hc1])")
        out.append("")
    VH = " ".join(f"(v{a} : {B1(a)} ∨ {B2(a)})" for a in range(q))
    VA = " ".join(f"v{a}" for a in range(q))
    def sepfact(yv, wyv, za, zb, p, r, hl, hh):
        lo, hi = min(p, r), max(p, r); D = ns[hi] - ns[lo]
        m = floor(za * D - Q); assert m + Q <= za * D and zb * D <= m + 1 - Q
        return (f"(not_both (wy := {wyv}) (y := {yv}) (w := w) (kc := {KC}) (na := {L(ns[lo])}) (nb := {L(ns[hi])}) "
                f"(z0 := {L(za)}) (z1 := {L(zb)}) ({m}) hkc {hl} {hh} (by norm_num) (by norm_num) (by norm_num))"), lo, hi
    blemmas = []
    def block_lemma(bi, b):
        z1a, z1b = F(b[0][0]), F(b[0][1]); z2a, z2b = F(b[1][0]), F(b[1][1]); a = b[2]
        o = [f"theorem {name}_b{bi} (w c y₁ y₂ wy₁ wy₂ : ℝ) (hkc : (0 : ℝ) < {KC})",
             f"    (bl1 : {L(z1a)} ≤ y₁ / {KC}) (bh1 : y₁ / {KC} ≤ {L(z1b)}) (bl2 : {L(z2a)} ≤ y₂ / {KC}) (bh2 : y₂ / {KC} ≤ {L(z2b)})",
             f"    {VH} : False := by",
             f"  by_cases hx : {B1(a)}"]
        for start, path, endstmt in ((True, b[3], "exact HN hx"), (False, b[4], "exact hx HN")):
            o.append("  · " + ("-- from x_a" if start else "-- from not x_a"))
            cur, sign, hyp = a, start, "hx"
            for st, (typ, p, r) in enumerate(path):
                other = r if cur == p else p
                assert cur in (p, r)
                if typ == "E1":
                    assert sign is True
                    fact, lo, hi = sepfact("y₁", "wy₁", z1a, z1b, p, r, "bl1", "bh1")
                    pair = f"⟨{hyp}, h⟩" if cur == lo else f"⟨h, {hyp}⟩"
                    o.append(f"    have hN{st} : ¬ {B1(other)} := fun h => {fact} {pair}")
                    sign = False
                else:
                    assert sign is False
                    fact, lo, hi = sepfact("y₂", "wy₂", z2a, z2b, p, r, "bl2", "bh2")
                    mine, theirs = f"(v{cur}.resolve_left {hyp})", f"(v{other}.resolve_left h)"
                    pair = f"⟨{mine}, {theirs}⟩" if cur == lo else f"⟨{theirs}, {mine}⟩"
                    o.append(f"    have hN{st} : {B1(other)} := by by_contra h; exact {fact} {pair}")
                    sign = True
                cur, hyp = other, f"hN{st}"
            assert cur == a and sign == (not start)
            o.append(f"    {endstmt.replace('HN', hyp)}")
        o.append("")
        blemmas.append(o)
    runs = []
    for b in lf["blocks"]:
        z1 = (F(b[0][0]), F(b[0][1]))
        if not runs or runs[-1][0] != z1: runs.append((z1, []))
        runs[-1][1].append(b)
    counter = [0]
    def block_call(b, pad, hyps):
        bi = counter[0]; counter[0] += 1; block_lemma(bi, b)
        z1a, z1b = F(b[0][0]), F(b[0][1]); z2a, z2b = F(b[1][0]), F(b[1][1])
        (l1, h1n), (l2, h2n) = hyps
        return [f"{pad}exact {name}_b{bi} w c y₁ y₂ wy₁ wy₂ hkc (le_trans (by norm_num) {l1}) (le_trans {h1n} (by norm_num)) "
                f"(le_trans (by norm_num) {l2}) (le_trans {h2n} (by norm_num)) {VA}"]
    def z_tree(items, var, keyf, sub, pad, depth, lh, hh):
        if len(items) == 1: return sub(items[0], pad, (lh, hh))
        mid = len(items) // 2; bnd = keyf(items[mid])[0]
        o = [f"{pad}rcases le_total ({var}) {L(bnd)} with t{depth} | t{depth}"]
        left = z_tree(items[:mid], var, keyf, sub, pad + "  ", depth + 1, lh, f"t{depth}")
        right = z_tree(items[mid:], var, keyf, sub, pad + "  ", depth + 1, f"t{depth}", hh)
        o.append(f"{pad}· " + left[0].strip()); o += left[1:]
        o.append(f"{pad}· " + right[0].strip()); o += right[1:]
        return o
    def run_sub(run, pad, h1):
        z1, blocks = run
        return z_tree(blocks, f"y₂ / {KC}", lambda b: (F(b[1][0]), F(b[1][1])), lambda b, p, h2: block_call(b, p, (h1, h2)), pad, 50, "zl1", "zh1")
    body = z_tree(runs, f"y₁ / {KC}", lambda r: r[0], run_sub, "  ", 0, "zl0", "zh0")
    for o in blemmas: out += o
    out += [f"theorem {name} (w c y₁ y₂ : ℝ) {RH}",
            f"    (hy0 : {L(R1[0])} ≤ y₁) (hy1 : y₁ ≤ {L(R1[1])}) (hY0 : {L(R2[0])} ≤ y₂) (hY1 : y₂ ≤ {L(R2[1])}) :",
            f"    KPhase {k0} w c y₁ y₂ := by",
            "  intro wy₁ wy₂",
            f"  have hkc : (0 : ℝ) < {KC} := by linarith only [hc0]"]
    Z = [(R1[0] / (K + c1), R1[1] / (K + c0)), (R2[0] / (K + c1), R2[1] / (K + c0))]
    for i, (yv, (zl, zh)) in enumerate([("y₁", Z[0]), ("y₂", Z[1])]):
        hl, hh = ("hy0", "hy1") if i == 0 else ("hY0", "hY1")
        out.append(f"  have zl{i} : {L(zl)} ≤ {yv} / {KC} := by rw [le_div_iff₀ hkc]; linarith only [{hl}, hc1]")
        out.append(f"  have zh{i} : {yv} / {KC} ≤ {L(zh)} := by rw [div_le_iff₀ hkc]; linarith only [{hh}, hc0]")
    out.append("  by_contra H")
    for a in range(q):
        out.append(f"  have v{a} : {B1(a)} ∨ {B2(a)} := by")
        out.append(f"    by_contra h; exact H (kphase_witness ({name}_g{a} w c hw0 hw1 hc0 hc1) (not_or.1 h).1 (not_or.1 h).2)")
    out += body
    return out
# (w, c) tree reconstruction
rects = {tuple(map(F, lf["rect"])): lf for lf in data}
names = {}
leaves = list(data); mods = []
for ci in range(0, len(leaves), CHUNK):
    mod = f"KPhase{case}_{ci // CHUNK}"; mods.append(mod)
    W = ["import LonelyRunner.LRC.Spec.KPhaseN\n", f"/-! k-phase certificate, case {case}, leaves {ci}–{min(ci + CHUNK, len(leaves)) - 1}.",
         "Generated by `experiments/n8/lower/order6/box/k_phase_lean_gen_v1.py` (E1100). -/\n",
         "set_option linter.style.longLine false\nset_option linter.unusedVariables false\n",
         f"namespace LRC.SpecN.GridBox.KPhase{case}\n\nopen LRC.SpecN.GridBox\n"]
    for li, lf in enumerate(leaves[ci:ci + CHUNK]):
        nm = f"r{ci + li}"; names[tuple(map(F, lf["rect"]))] = f"LRC.SpecN.GridBox.KPhase{case}.{nm}"
        W += leaf(nm, lf); W.append("")
    W.append(f"end LRC.SpecN.GridBox.KPhase{case}")
    open(os.path.join(outdir, mod + ".lean"), "w").write("\n".join(W) + "\n")
def inside(r, n): return n[0] <= r[0] and r[1] <= n[1] and n[2] <= r[2] and r[3] <= n[3]
def tree(n, hb, pad, d):
    w0, w1, c0, c1 = n
    if n in rects:
        return [f"{pad}exact {names[n]} w c y₁ y₂ {hb[0]} {hb[1]} {hb[2]} {hb[3]} hy0 hy1 hY0 hY1"]
    if not any(inside(r, n) for r in rects):
        A = max(abs(c0), abs(c1)); assert w0 > R + A and w1 < 1 - R - A, ("uncovered node", n)
        return [f"{pad}exfalso; have hA : |c| ≤ {L(A)} := abs_le.2 ⟨by linarith, by linarith⟩",
                f"{pad}rcases hgate with h | h <;> linarith"]
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; kids = [((w0, m, c0, c1), ("left")), ((m, w1, c0, c1), "right")]; var = "w"
    else:
        m = (c0 + c1) / 2; kids = [((w0, w1, c0, m), "left"), ((w0, w1, m, c1), "right")]; var = "c"
    h = f"s{d}"
    o = [f"{pad}rcases le_total {var} {L(m)} with {h} | {h}"]
    for (kid, side) in kids:
        nb = list(hb)
        if var == "w": nb[1 if side == "left" else 0] = h
        else: nb[3 if side == "left" else 2] = h
        sub = tree(kid, nb, pad + "  ", d + 1)
        o.append(f"{pad}· " + sub[0].strip()); o += sub[1:]
    return o
T = [*(f"import LonelyRunner.LRC.Spec.{m}" for m in mods), "",
     f"/-! k-phase lemma, case {case} (E1100): the (w, c) tree over the certificate rectangles; nodes outside the",
     "gate-reachable phases close by the gate hypothesis.  Generated by `k_phase_lean_gen_v1.py`. -/\n",
     "set_option linter.style.longLine false\n", "namespace LRC.SpecN.GridBox\n"]
T.append(f"theorem kPhase_{case} (w c y₁ y₂ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hc0 : {L(cr[0])} ≤ c) (hc1 : c ≤ {L(cr[1])})")
T.append(f"    (hgate : w ≤ 1 / 8 + |c| ∨ 7 / 8 - |c| ≤ w)")
T.append(f"    (hy0 : {L(R1[0])} ≤ y₁) (hy1 : y₁ ≤ {L(R1[1])}) (hY0 : {L(R2[0])} ≤ y₂) (hY1 : y₂ ≤ {L(R2[1])}) :")
T.append(f"    KPhase {k0} w c y₁ y₂ := by")
T += tree((F(0), F(1), cr[0], cr[1]), ["hw0", "hw1", "hc0", "hc1"], "  ", 0)
T.append("\nend LRC.SpecN.GridBox")
open(os.path.join(outdir, f"KPhase{case}N.lean"), "w").write("\n".join(T) + "\n")
print(case, "leaves", len(leaves), "modules", len(mods))
