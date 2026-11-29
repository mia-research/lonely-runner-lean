# X24 side-certificate pilot generator, v1 (2026-11-29).  For pilot split roots (from
# the plane census x24_split_planes_v1), search and verify TWO-SIDED schema-6
# side-window certificates exactly (Fractions), and emit the Lean pilot file in the
# Fresh.BandRepOff_1 per-box skeleton (SideWindowCertV + offbox_swv/noCarve per side).
#
# Certificate form per side (the h3/E846 shape, 25-anchored):
#   plane h = c*rho7 - 25*rho_j  (Lean: pairL 6 (j+1) c 25),  side = {h g <= 0}
#   window X = 25/v_ka (ka = 6, na = 25),  Y = nb/v_kb
#   hv1: v_ka <= na;  hv2: na*v_kb <= nb*v_ka;  hv3: nb <= 7*v_kb;
#   hv4(i): (8 j_i + 1) * v_ka <= na * v_i;  hv5(i): nb * v_i <= (8 j_i + 7) * v_kb
# verified at EVERY point of box ∩ side via the polytope-extrema reduction (a linear
# form attains its min on box ∩ {h <= 0} at a corner on-side or an edge-plane point —
# the same candidates the Lean SideVertex quantifies over), with the family
# inequalities re-derived from FACE BOUNDS + the side condition only (so the Lean
# linarith proofs, which have exactly those hypotheses, close).
# usage: python -I x24_side_pilot_gen_v1.py <out.lean>
import sys, json
from fractions import Fraction as F
from itertools import product

DIR = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8/'

def corners(n, D):
    return [tuple(F(n[i] + ((m >> i) & 1), D) for i in range(6)) for m in range(64)]

def candidates(n, D, jlean, c):
    """the extrema candidate set of box ∩ {c*x7 - 25*xj <= 0}: on-side corners and
    edge-plane points (one free coordinate solved from h = 0) — Lean index 6 = x7,
    lean index j+1 = xj; index 0 pinned to 1."""
    cands = []
    for v in corners(n, D):
        h = c * v[5] - 25 * v[jlean]
        if h <= 0:
            cands.append((v, False))   # corner, strict-or-boundary
    # edge-plane points: free coordinate i0 (lean 1..6), others at faces
    for i0 in range(1, 7):
        for m in range(64):
            v = [F(n[i] + ((m >> i) & 1), D) for i in range(6)]
            if i0 == 6:
                # solve c*x7 = 25*xj for x7
                x7 = F(25 * v[jlean], c)
                lo, hi = F(n[5], D), F(n[5] + 1, D)
                if lo < x7 < hi:
                    v[5] = x7
                    cands.append((tuple(v), True))
            elif i0 == jlean + 1:
                # solve 25*xj = c*x7 for xj
                xj = F(c * v[5], 25)
                lo, hi = F(n[jlean], D), F(n[jlean] + 1, D)
                if lo < xj < hi:
                    v[jlean] = xj
                    cands.append((tuple(v), True))
            else:
                # plane does not involve i0: an edge with i0 free has h varying —
                # h=0 achievable iff the h-range straddles 0
                vv = tuple(v)
                h1 = c * vv[5] - 25 * vv[jlean]
                if h1 == 0:
                    cands.append((vv, True))
    return cands

def lin_min_max(c_form, cands):
    """min/max of the linear form over the candidate set; the form is a list of 7
    coefficients over lean indices (index 0 = the pinned 1)"""
    mn = mx = None
    for v, _ in cands:
        val = c_form[0] + sum(c_form[i + 1] * v[i] for i in range(6))
        if mn is None or val < mn: mn = val
        if mx is None or val > mx: mx = val
    return mn, mx

def side_search(n, D, jlean, c, side):
    """search (kb, nb, laps) for one side.  side = 'LE': c*x7 - 25*xj <= 0;
    side = 'GE': 25*xj - c*x7 <= 0 (the negated form — Lean: pairL (j+1) 6 25 c).
    Returns (kb, nb, laps) or None.  kb/laps in LEAN indices (0..6)."""
    # candidates for this side's form: LE uses h = c*v7 - 25*vj <= 0; GE uses the
    # negated form, i.e. the complementary half
    def hval(v):
        return c * v[5] - 25 * v[jlean]
    cands = []
    for v in corners(n, D):
        h = hval(v)
        if (side == 'LE' and h <= 0) or (side == 'GE' and h >= 0):
            cands.append((v, False))
    for i0 in range(1, 7):
        for m in range(64):
            v = [F(n[i] + ((m >> i) & 1), D) for i in range(6)]
            if i0 == 6:
                x7 = F(25 * v[jlean], c)
                if F(n[5], D) < x7 < F(n[5] + 1, D):
                    v[5] = x7
                    h = hval(v)
                    if (side == 'LE' and h <= 0) or (side == 'GE' and h >= 0):
                        cands.append((tuple(v), True))
            elif i0 == jlean + 1:
                xj = F(c * v[5], 25)
                if F(n[jlean], D) < xj < F(n[jlean] + 1, D):
                    v[jlean] = xj
                    h = hval(v)
                    if (side == 'LE' and h <= 0) or (side == 'GE' and h >= 0):
                        cands.append((tuple(v), True))
            else:
                vv = tuple(v)
                if hval(vv) == 0:
                    cands.append((vv, True))
    if not cands:
        return None
    # hv1: max v6 (lean index 6 = x7) <= 25
    mx7 = max(v[5] for v, _ in cands)
    if mx7 > 25:
        return None
    comb = [e for k in range(0, 33) for e in (8 * k + 1, 8 * k + 7) if e >= 7]
    for kb in range(0, 7):
        for nb in comb:
            # hv3: nb <= 7 * v_kb over the polytope: min of 7*v_kb - nb >= 0
            if kb == 0:
                mn3 = 7 * 1 - nb
            else:
                mn3 = 7 * min(v[kb - 1] for v, _ in cands) - nb
            if mn3 < 0:
                continue
            # hv2: na*v_kb <= nb*v_ka: min of nb*v_ka - na*v_kb >= 0
            mka_max = max(v[5] for v, _ in cands)
            mka_min = min(v[5] for v, _ in cands)
            if kb == 0:
                mn2 = nb * mka_min - 25
            elif kb == 6:
                mn2 = (nb - 25) * mka_min
            else:
                mn2 = nb * mka_min - 25 * max(v[kb - 1] for v, _ in cands)
            if mn2 < 0:
                continue
            # hv4/hv5 per reading: find the lap j_i (lean lap, gap [8j+1, 8j+7])
            laps = [0] * 7
            okall = True
            for i in range(1, 7):
                # hv4(i): (8j+1)*v_ka <= na*v_i: min of 25*v_i - (8j+1)*v_ka >= 0
                # hv5(i): nb*v_i <= (8j+7)*v_kb: min of (8j+7)*v_kb - nb*v_i >= 0
                found = None
                for lap in range(0, 9):
                    a = 8 * lap + 1
                    b = 8 * lap + 7
                    vi_max = max(v[i - 1] for v, _ in cands) if i != 0 else F(1)
                    vi_min = min(v[i - 1] for v, _ in cands) if i != 0 else F(1)
                    m4 = 25 * vi_min - a * mka_max
                    if kb == 0:
                        m5 = b - nb * vi_max
                    elif kb == 6:
                        m5 = b * mka_min - nb * vi_max
                    else:
                        m5 = b * min(v[kb - 1] for v, _ in cands) - nb * vi_max
                    if m4 >= 0 and m5 >= 0:
                        found = lap
                        break
                if found is None:
                    okall = False
                    break
                laps[i] = found
            if okall:
                return (kb, nb, laps)
    return None

def main():
    outlean = sys.argv[1]
    # planes in rank order (from the census table), skipping c ≡ 0 mod 8 (the zone
    # centers — the pinch X*rho_j = c is NOT clear there)
    planes = []
    for line in open(DIR + 'x24_split_planes_v1_census.txt'):
        j, c, cnt = map(int, line.split())
        if c % 8 == 0:
            continue
        planes.append((j, c, cnt))
    splits = [tuple(int(x) for x in l.split()) for l in open(DIR + 'x24_rootcover_v1_splits.txt')]
    P = lambda *a: print(*a, flush=True)

    # regenerate per-plane root lists lazily and search until K two-sided successes
    K = 4
    found = []   # (j, c, n, kbL, nb, lapsLE, lapsGE)
    tried = 0
    for (j, c, cnt) in planes[:14]:
        got = 0
        for n in splits:
            n7 = n[5]
            if not (25 * n[j] <= c * (n7 + 1) and 25 * (n[j] + 1) >= c * n7):
                continue
            tried += 1
            if tried > 900:
                break
            sLE = side_search(n, 1, j, c, 'LE')
            if sLE is None:
                continue
            sGE = side_search(n, 1, j, c, 'GE')
            if sGE is None:
                continue
            found.append((j, c, n, sLE, sGE))
            got += 1
            if got >= K:
                break
        P('plane (j=%d, c=%d): %d two-sided roots (cumulative %d)' % (j, c, got, len(found)))
        if len(found) >= K:
            break
    P('two-sided pilot roots found:', len(found))
    if not found:
        P('NO two-sided roots found in the searched planes — pilot aborted')
        return

    # ---------- emit the Lean pilot ----------
    L = []
    w = L.append
    w('import Fresh.BandCertDataExt')
    w('')
    w('/-!')
    w('# X24 side-certificate pilot: two-sided schema-6 certificates for split roots')
    w('')
    w('Pilot for the X24 split tranche (the 36,779 D = 1 roots of the slot census with')
    w('no uniform-lap certificate).  The plane census `x24_split_planes_v1.py` shows')
    w('EVERY split root straddles a 25-anchored comb plane `25 * rho_j = c * rho7` (the')
    w('h3/E846 tangency pattern in the (rho_j, rho7) pairs; the modal plane')
    w('`25 * rho6 = 23 * rho7` straddles 14,124 roots).  This file lands the pilot: for')
    w('%d verified roots, BOTH closed sides of the plane carry a `SideWindowCertV`' % len(found))
    w('(window `X = 25/rho7` = the pinch point, `Y = nb/rho_kb`; the families hv1-hv5')
    w('hold at every vertex of the side region — verified exact data-side by')
    w('`x24_side_pilot_gen_v1.py` over the polytope-extrema candidate set, and re-derived')
    w('here from the face bounds and the side condition by `linarith`).  Consumption:')
    w('`Fresh.BandNoCarve.BandSideWindowV` (schema class 6) — the hX24 slot\'s OTHER')
    w('disjunct.  Nothing existing is edited.')
    w('-/')
    w('')
    w('namespace Fresh.X24SidePilot')
    w('')
    w('open Fresh.BandNoCarve')
    w('')
    for idx, (j, c, n, sLE, sGE) in enumerate(found, start=1):
        jl = j + 1   # lean index of rho_{j+2}
        tag = 'b%02d' % idx
        w('/-- Split root %d: cells rho2..rho7 = %s at D = 1; plane `c*v6 - 25*v%d = 0`' % (idx, list(n), jl))
        w('(`25 * rho%d = %d * rho7`), two-sided.' % (j + 2, c))
        w('-/')
        w('noncomputable def %sLo : Fin 7 → ℝ := ![1, %s]' %
          (tag, ', '.join('(%d:ℝ)/1' % n[i] for i in range(6))))
        w('noncomputable def %sHi : Fin 7 → ℝ := ![1, %s]' %
          (tag, ', '.join('(%d:ℝ)/1' % (n[i] + 1) for i in range(6))))
        # laps per side (lean lap vector; index 0 = 0 placeholder)
        for sname, s in (('m', sLE), ('p', sGE)):
            kb, nb, laps = s
            w('def j%s%s : Fin 7 → ℤ := ![0, %s]' %
              (sname, tag, ', '.join(str(laps[i]) for i in range(1, 7))))
        w('')
        # FaceV helper
        w('theorem %sFaceV (a : Fin 7 → ℝ) (v : Fin 7 → ℝ)' % tag)
        w('    (hv : SideVertex %sLo %sHi a v) :' % (tag, tag))
        w('    (1 : ℝ) ≤ v 0 ∧ v 0 ≤ 1 ∧ ' +
          ' ∧ '.join('(%d:ℝ) ≤ v %d ∧ v %d ≤ %d' % (n[i - 1], i, i, n[i - 1] + 1) for i in range(1, 7)) +
          ' := by')
        w('  have hb := sideVertex_box (by')
        w('    intro i')
        w('    fin_cases i <;>')
        w('      norm_num [%sLo, %sHi, Matrix.cons_val_zero,' % (tag, tag))
        w('        Matrix.cons_val_succ]) hv')
        w('  have h0 := sideVertex_pinned ⟨rfl, rfl⟩ hv')
        w('  refine ⟨by linarith, by linarith, ' +
          ', '.join('(hb %d).1, (hb %d).2' % (i, i) for i in range(1, 7)) + '⟩')
        w('')
        for sname, s, pl, side in (('m', sLE, 'pairL 6 %d %d 25' % (jl, c), 'LE'),
                                   ('p', sGE, 'pairL %d 6 25 %d' % (jl, c), 'GE')):
            kb, nb, laps = s
            w('/-- The %s-side certificate of root %d (side `%s · g ≤ 0`): window' % (sname, idx, pl))
            w('`X = 25/rho7`, `Y = %d/v_kb` (`kb = %d`), laps `%s`.' % (nb, kb, list(laps)))
            w('-/')
            w('noncomputable def offc%s%s : SideWindowCertV :=' % (sname, tag))
            w('  { lo := %sLo' % tag)
            w('    hi := %sHi' % tag)
            w('    a := %s' % pl)
            w('    na := 25')
            w('    ka := 6')
            w('    nb := %d' % nb)
            w('    kb := %d' % kb)
            w('    j := j%s%s' % (sname, tag))
            w('    hp0 := ⟨rfl, rfl⟩')
            w('    hlo := by')
            w('      intro i')
            w('      fin_cases i <;>')
            w('        norm_num [%sLo, %sHi, Matrix.cons_val_zero,' % (tag, tag))
            w('          Matrix.cons_val_succ]')
            w('    hposka := by')
            w('      rw [show %sLo 6 = (%d:ℝ) from rfl]' % (tag, n[5]))
            w('      norm_num')
            w('    hposkb := by')
            if kb == 0:
                w('      simp [%sLo]' % tag)
            else:
                w('      rw [show %sLo %d = (%d:ℝ) from rfl]' % (tag, kb, n[kb - 1]))
                w('      norm_num')
            w('    hposlo := by')
            w('      intro i')
            w('      fin_cases i <;>')
            w('        norm_num [%sLo, Matrix.cons_val_zero,' % tag)
            w('          Matrix.cons_val_succ]')
            # hv1: v_ka(=6) <= na(=25): from face bounds: v6 <= hi6 <= 25
            w('    hv1 := by')
            w('      intro v hvx')
            w('      have h0 := sideVertex_pinned ⟨rfl, rfl⟩ hvx')
            w('      obtain ⟨f0l, f0h, f1l, f1h, f2l, f2h, f3l, f3h, f4l, f4h, f5l, f5h,')
            w('        f6l, f6h⟩ := %sFaceV a v hvx' % tag)
            w('      rw [h0]')
            w('      linarith')
            # hv2: na*v_kb <= nb*v_ka: 25*v_kb <= nb*v6
            w('    hv2 := by')
            w('      intro v hvx')
            w('      have hs := sideVertex_side hvx')
            w('      rw [linForm_%s] at hs' % ('pairL' ))
            w('      obtain ⟨f0l, f0h, f1l, f1h, f2l, f2h, f3l, f3h, f4l, f4h, f5l, f5h,')
            w('        f6l, f6h⟩ := %sFaceV a v hvx' % tag)
            w('      linarith')
            # hv3: nb <= 7*v_kb
            w('    hv3 := by')
            w('      intro v hvx')
            w('      have h0 := sideVertex_pinned ⟨rfl, rfl⟩ hvx')
            w('      obtain ⟨f0l, f0h, f1l, f1h, f2l, f2h, f3l, f3h, f4l, f4h, f5l, f5h,')
            w('        f6l, f6h⟩ := %sFaceV a v hvx' % tag)
            w('      rw [h0]')
            w('      linarith')
            # hv4/hv5
            for hvn, jv in (('hv4', 'j%sm' % (''),),):
                pass
            for hvn in ('hv4', 'hv5'):
                w('    %s := by' % hvn)
                w('      intro v hvx')
                w('      have hs := sideVertex_side hvx')
                w('      rw [linForm_pairL] at hs')
                w('      obtain ⟨f0l, f0h, f1l, f1h, f2l, f2h, f3l, f3h, f4l, f4h, f5l, f5h,')
                w('        f6l, f6h⟩ := %sFaceV a v hvx' % tag)
                w('      refine swc_forallFin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_')
                jn = 'j%s%s' % (sname, tag)
                w('      all_goals norm_num [%s_k0, %s_k1, %s_k2, %s_k3, %s_k4, %s_k5, %s_k6,' %
                  (jn, jn, jn, jn, jn, jn, jn))
                w('        Matrix.cons_val_zero, Matrix.cons_val_succ]')
                w('      all_goals linarith')
            w('  }')
            w('')
            w('theorem offbox%s%s_swv (g : Fin 7 → ℝ)' % (sname, tag))
            w('    (hbox : ∀ i, %sLo i ≤ g i ∧ g i ≤ %sHi i)' % (tag, tag))
            w('    (hs : linForm (%s) g ≤ 0) : BandSideWindowV g :=' % pl)
            w('  ⟨offc%s%s, hbox, hs⟩' % (sname, tag))
            w('')
            w('theorem offbox%s%s_noCarve (g : Fin 7 → ℝ)' % (sname, tag))
            w('    (hbox : ∀ i, %sLo i ≤ g i ∧ g i ≤ %sHi i)' % (tag, tag))
            w('    (hs : linForm (%s) g ≤ 0) : Fresh.Certs.NoCarve g :=' % pl)
            w('  sideWindowCertV_noCarve offc%s%s g hbox hs' % (sname, tag))
            w('')
        # the j_k* lemmas (needed by the norm_num discharges)
        for sname, s in (('m', sLE), ('p', sGE)):
            kb, nb, laps = s
            for i in range(7):
                w('theorem j%s%s_k%d : j%s%s %d = %d := rfl' % (sname, tag, i, sname, tag, i, laps[i]))
            w('')
    w('end Fresh.X24SidePilot')
    with open(outlean, 'w') as f:
        f.write('\n'.join(L) + '\n')
    P('wrote', outlean, '(%d lines)' % len(L))

if __name__ == '__main__':
    main()
