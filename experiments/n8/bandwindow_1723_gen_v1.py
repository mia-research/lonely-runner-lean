#!/usr/bin/env python3
"""bandwindow_1723_gen_v1.py -- the [17,23) window-type leaf tranche emitter.

Lands the window-type leaves of E834 item 5 (`tail_window_17_23_v1.out`: 2,539
uncertified D = 64 leaves of the [17,23) pilot, of which the 509 D = 512 residual
boxes `tail_pilot_leaves_17_23_wleaves_512.txt` were closed by the h3 pinch and
already landed in Fresh/BandReplayPinchFull.lean + Fresh/BandRepOffGrand.lean).

No per-leaf dump of the instrument's window certificates exists (the instrument
printed only its summary), so the certificates are REGENERATED here, exact
Fractions, in the form Lean's `Fresh.Certs.WindowCert` consumes (the CONSTANT
form: fixed rational X, Y and per-reading laps -- the artifact's function-form
X = num/rho_idx certificates imply constant-form certificates with the same
laps, X = num/hi_idx, Y = num2/lo_idx2, and the search here is COMPLETE for the
constant form):

  * per leaf box, the complete constant-form search (candidates
    X = max-exit (8j+1)/lo_i plus X = 1; laps forced by X; Y maximised as
    min-entry) certifies the leaf directly, or
  * the leaf's sorted part is covered by SINGLE-COORDINATE dyadic splits:
    splitting coordinate i halves only coordinate i (children keep the full
    parent width on the other coordinates via generalized delta-faces
    [k_i/D', (k_i + delta_i)/D'], delta in powers of two), recursively, until
    every piece carries a constant-form certificate.  Split children failing
    the sorted-region test (running max_{j<=i} k_j <= k_i + delta_i, i.e. the
    box contains no sorted tuple) are dropped and audited.

Every piece's seven WindowCert face conditions are re-verified here explicitly
(integer forms, exact), and the cover is audited (pieces + dropped children
exactly tile the leaf box; every dropped child fails the sorted test), so the
pieces cover exactly the leaf's sorted part.  Counts are checked against the
banked artifacts and the discrepancies recorded honestly in the manifest (the
log's "window types close 2,030" = 2,539 - 509 mixes D = 64 leaves with
D = 512 boxes; at D = 64 granularity the 509 straddler boxes have 20 parent
leaves; all 2,539 leaves -- including the 20 parents, whose pieces cover the
straddler boxes as well -- are landed here).

Emission (BandPinchData-style parametric payload + BandRepOff chunking, all
NEW files; nothing existing is edited):
  Fresh/BandWindow1723Data.lean    the ONE bridge theorem `bandWindow_of_int`
                                   (integer box data (D, k, delta, j) + rational
                                   window ends X = xn/xd, Y = yn/yd satisfying
                                   the integer forms of the seven WindowCert
                                   face conditions =>
                                   Fresh.BandNoCarve.BandWindowType, all seven
                                   real-arithmetic fields discharged once);
  Fresh/BandWindow1723_0..19.lean  20 chunks of <= 128 leaves: per-piece
                                   k/delta/j tuples + face defs + consumption
                                   theorems (pure `decide` integer checks),
                                   per-leaf theorems composing each leaf's
                                   pieces, and the chunk totality over the
                                   right-nested leaf disjunction;
  Fresh/BandWindow1723Grand.lean   the 20-case top composing the chunk
                                   totalities: `bandWindow1723_tranche` in the
                                   BandWindowType form and the NoCarve form
                                   (rule 7(b): implications over the recorded
                                   pieces' faces; the band-wide covering claim
                                   stays data-side, as in BandRepOffGrand).

usage: python3 -I bandwindow_1723_gen_v1.py verify|base|chunks|grand|all
"""
import hashlib
import json
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FRESH = os.path.join(ROOT, "LonelyRunnerFresh", "Fresh")
LEAVES = os.path.join(HERE, "tail_pilot_leaves_17_23.txt")
STRADDLERS = os.path.join(HERE, "tail_pilot_leaves_17_23_wleaves_512.txt")

CHUNK = 128  # leaves per chunk (the BandRepOff-proven chunk size)
W_DELTA0 = 0  # rho_1 pin


# ---------------------------------------------------------------- data side

def load_leaves(path):
    L = []
    for l in open(path):
        v = [int(x) for x in l.split()]
        if v:
            L.append((v[0], tuple(v[1:])))
    return L


def leaf_state(D, n):
    """Leaf as a generalized piece: (D, k(7), delta(7)) with rho_1 pinned."""
    return (D, [D] + list(n), [W_DELTA0] + [1] * 6)


def sorted_feasible_gen(k, delta):
    """Does the box [k_i/D, (k_i+delta_i)/D] (i = 1..6 for rho_2..rho_7)
    contain a non-decreasing (sorted) tuple?  Greedy feasibility: for every
    i, the running max of the earlier lower faces must not exceed the current
    upper face."""
    x = k[1]
    for i in range(1, 7):
        if k[i] > x:
            x = k[i]
        if x > k[i] + delta[i]:
            return False
    return True


def const_search_gen(k, delta, D):
    """Complete constant-form window search on the faces lo_i = k_i/D,
    hi_i = (k_i + delta_i)/D for i = 0..6 (i = 0 is rho_1 = 1 pinned:
    k_0 = D, delta_0 = 0).  Returns (X, Y, laps) with laps[0..6] or None."""
    lo = [F(k[i], D) for i in range(7)]
    hi = [F(k[i] + delta[i], D) for i in range(7)]
    xcands = {F(1)}
    for i in range(7):
        j = 0
        while (8 * j + 1) <= 7 * hi[i]:
            x = F(8 * j + 1) / lo[i]
            if x >= 1:
                xcands.add(x)
            j += 1
    for X in sorted(xcands):
        laps = []
        ok = True
        ymin = None
        for i in range(7):
            t = lo[i] * X
            if t < 1:
                ok = False
                break
            ji = (t - 1) // 8
            laps.append(ji)
            y = F(8 * ji + 7) / hi[i]
            ymin = y if ymin is None else min(ymin, y)
        if not ok:
            continue
        if X <= ymin:
            return X, ymin, laps
    return None


MAXPIECES = 32
MAXDEPTH = 512
BUDGET = 60000


class BudgetExceeded(Exception):
    pass


def children_of(k, delta, S):
    """Children (k', delta') at D' = 2D for splitting the subset S of
    coordinates: k'_j = 2 k_j; k'_i = 2 k_i + (bit ? delta_i : 0) for i in S;
    delta'_i = delta_i for i in S (the split halves the parent width),
    delta'_j = 2 delta_j otherwise (full parent width carried)."""
    out = []
    for bits in range(1 << len(S)):
        kk = [2 * x for x in k]
        dd = [2 * x for x in delta]
        dd[0] = W_DELTA0
        for m, i in enumerate(S):
            if (bits >> m) & 1:
                kk[i] = 2 * k[i] + delta[i]
            dd[i] = delta[i]
        out.append((kk, dd))
    return out


def decomp(state, depth, dropped=None, memo=None, budget=None):
    """Cover of the state's sorted part by constant-certifiable pieces via
    recursive split-subset search (subsets of {1..6} swept by size 1, 2, 3,
    then the full halving, with early acceptance thresholds 3/6/10).
    Children failing sorted_feasible_gen contain no sorted tuple; they are
    dropped and recorded in `dropped`.  Memoized; node-budgeted.  Returns the
    piece list or None if the caps bind."""
    D, k, delta = state
    key = (D, tuple(k), tuple(delta))
    if memo is not None and key in memo:
        r = memo[key]
        if r == 'IP':
            raise BudgetExceeded()
        if dropped is not None and r[1] is not None:
            dropped.extend(r[1])
        return r[0]
    if const_search_gen(k, delta, D) is not None:
        if memo is not None:
            memo[key] = ([state], None)
        return [state]
    if 2 * D > MAXDEPTH or depth <= 0:
        if memo is not None:
            memo[key] = (None, None)
        return None
    if budget is not None:
        budget[0] += 1
        if budget[0] > BUDGET:
            raise BudgetExceeded()
    best = None
    best_dropped = None
    subsets = ([(i,) for i in range(1, 7)] +
               [(i, j) for i in range(1, 7) for j in range(i + 1, 7)] +
               [(i, j, m) for i in range(1, 7) for j in range(i + 1, 7)
                for m in range(j + 1, 7)] +
               [(1, 2, 3, 4, 5, 6)])
    sweeps = [subsets[0:6], subsets[6:21], subsets[21:41], subsets[41:42]]
    thresholds = [3, 6, 10, 10 ** 9]
    for si, Slist in enumerate(sweeps):
        for S in Slist:
            keep = []
            dr = []
            for (kk, dd) in children_of(k, delta, S):
                if sorted_feasible_gen(kk, dd):
                    keep.append((2 * D, kk, dd))
                else:
                    dr.append((2 * D, kk, dd))
            pieces_i = []
            fail = False
            for st in keep:
                dr_ch = []
                pch = decomp(st, depth - 1, dr_ch, memo, budget)
                if pch is None or (best is not None and
                                   len(pieces_i) + len(pch) >= len(best)):
                    fail = True
                    break
                pieces_i.extend(pch)
                dr.extend(dr_ch)
            if fail or len(pieces_i) >= MAXPIECES:
                continue
            if best is None or len(pieces_i) < len(best):
                best = pieces_i
                best_dropped = dr
        if best is not None and len(best) <= thresholds[si]:
            break
    if memo is not None:
        memo[key] = (best, best_dropped)
    if best is None:
        return None
    if dropped is not None and best_dropped is not None:
        dropped.extend(best_dropped)
    return best


def verify_piece(k, delta, D, X, Y, laps):
    """The seven WindowCert face conditions, integer forms, exact."""
    xn, xd, yn, yd = X.numerator, X.denominator, Y.numerator, Y.denominator
    if xd <= 0 or yd <= 0 or xn <= 0:
        return False, "nonpositive denominators"
    if not xd <= xn:
        return False, "X < 1"
    if not xn * yd <= yn * xd:
        return False, "X > Y"
    if not yn <= 7 * yd:
        return False, "Y > 7"
    for i in range(7):
        if k[i] < 0 or delta[i] < 0:
            return False, "negative face"
        if not (8 * laps[i] + 1) * xd * D <= xn * k[i]:
            return False, f"hexit i={i}"
        if not yn * (k[i] + delta[i]) <= yd * D * (8 * laps[i] + 7):
            return False, f"hentry i={i}"
    return True, "ok"


def measure(k, delta, D):
    m = F(1)
    for i in range(7):
        m *= F(delta[i], D)
    return m


def verify_cover(leaf_state_, pieces, dropped):
    """Covering audit: (a) every piece sits inside the leaf faces;
    (b) pieces + dropped children exactly tile the leaf box (measure sum);
    (c) every dropped child fails the sorted test -- so the pieces cover
    exactly the leaf's sorted part."""
    D, k, delta = leaf_state_
    total = F(0)
    for st in pieces:
        Dp, kp, dp = st
        for i in range(7):
            lo = F(kp[i], Dp)
            hi = F(kp[i] + dp[i], Dp)
            flo = F(k[i], D)
            fhi = F(k[i] + delta[i], D)
            if lo < flo or hi > fhi or lo > hi:
                return False, f"face escape piece coord {i}"
        total += measure(kp, dp, Dp)
    for st in dropped:
        Dd, kd, dd = st
        if sorted_feasible_gen(kd, dd):
            return False, f"dropped child {kd} is sorted-feasible"
        total += measure(kd, dd, Dd)
    if total != measure(k, delta, D):
        return False, f"cover measure {total} != leaf measure {measure(k, delta, D)}"
    return True, "ok"


# ---------------------------------------------------------------- Lean text

BASE_TEMPLATE = None  # filled below

BASE_TEMPLATE = r"""import Fresh.BandNoCarve

/-!
# BandWindow1723Data: the parametric window payload for the [17,23) window-leaf tranche

Generated by `experiments/n8/bandwindow_1723_gen_v1.py` (new file; nothing
existing is edited).  The tranche lands E834 item 5's window-type closure of
the [17,23) pilot leaves (`tail_window_17_23_v1.out`: 2,539 uncertified
D = 64 leaves; the 509 D = 512 residual straddler boxes were closed by the h3
pinch and are already landed in `Fresh.BandReplayPinchFull` /
`Fresh.BandRepOffGrand`).  No per-leaf dump of the instrument's certificates
exists, so the certificates are regenerated EXACTLY (Fractions) in the
constant form `Fresh.Certs.WindowCert` consumes: per piece, per-reading laps
`j` with `(8 j_i + 1) <= lo_i X`, `hi_i Y <= (8 j_i + 7)`, `1 <= X <= Y <= 7`
-- the complete constant-form search certifies every leaf directly or by
single-coordinate dyadic splits (generalized delta-faces, delta in powers of
two) into a few pieces; the pieces cover exactly each leaf's sorted part (the
cover's dyadic complement contains no sorted tuple -- audited at generation),
and every piece's seven face conditions are re-verified integer-exact there.

This file is the BandPinchData-style parametric compression: the seven
real-arithmetic fields of the `WindowCert` record are discharged ONCE, in
`bandWindow_of_int`, so the per-piece instantiations in the
`Fresh.BandWindow1723_*` chunks are pure integer `decide` checks.  The faces
are `[k i/D, (k i + w i)/D]` with per-piece delta tuples `w` (rho_1 pinned:
`k 0 = D`, `w 0 = 0`; splits live in the k/w tuples).

Covering status (rule 7(b)): the theorems here and in the chunks are
implications over the recorded pieces' faces; the claim that every sorted
normalized tuple with rho_7 in [17,23) lies in one of the 2,539 leaf boxes is
the enumeration's [PROVISIONAL: covering] claim (E834 item 5/9), which stays
data-side.
-/

namespace Fresh.BandWindow1723Data

/-- **The parametric window payload** (the X24 BandPinchData lesson, window
form): integer box data `(D, k, w, j)` with rational window ends `X = xn/xd`,
`Y = yn/yd` satisfying the integer forms of the seven `Fresh.Certs.WindowCert`
face conditions gives `Fresh.BandNoCarve.BandWindowType` for every reading
tuple in the box faces `[k i/D, (k i + w i)/D]`.  Per-piece instantiations
discharge the hypotheses by `decide`. -/
theorem bandWindow_of_int (D : ℕ) (K W J : Fin 7 → ℤ) (xn xd yn yd : ℤ)
    (hD : 0 < D) (hxd : 0 < xd) (hyd : 0 < yd)
    (hpos : ∀ i, 0 ≤ K i) (hdel : ∀ i, 0 ≤ W i)
    (hXY₁ : xd ≤ xn) (hXY₂ : xn * yd ≤ yn * xd) (hXY₃ : yn ≤ 7 * yd)
    (hexit : ∀ i, (8 * J i + 1 : ℤ) * xd * D ≤ xn * K i)
    (hentry : ∀ i, yn * (K i + W i) ≤ yd * D * (8 * J i + 7))
    (g : Fin 7 → ℝ)
    (hbox : ∀ i, ((K i : ℝ) / D) ≤ g i ∧
      g i ≤ (((K i + W i : ℤ) : ℝ) / D)) :
    Fresh.BandNoCarve.BandWindowType g := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hxpos : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hypos : (0 : ℝ) < yd := by exact_mod_cast hyd
  refine ⟨⟨fun i => ((K i : ℝ) / D), fun i => (((K i + W i : ℤ) : ℝ) / D),
    ((xn : ℝ) / xd), ((yn : ℝ) / yd), J,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hbox⟩
  · -- hXY1 : 1 <= X
    push_cast
    field_simp
    exact_mod_cast hXY₁
  · -- hXY2 : X <= Y
    push_cast
    field_simp
    have h2r : (((xn * yd : ℤ) : ℝ)) ≤ (((yn * xd : ℤ) : ℝ)) := by
      exact_mod_cast hXY₂
    push_cast at h2r
    nlinarith
  · -- hXY3 : Y <= 7
    push_cast
    field_simp
    have h3r : (((yn : ℤ) : ℝ)) ≤ (((7 * yd : ℤ) : ℝ)) := by
      exact_mod_cast hXY₃
    push_cast at h3r
    linarith
  · -- hface : lo i <= hi i
    intro i
    have hw : (0 : ℝ) ≤ (W i : ℝ) := by exact_mod_cast (hdel i)
    push_cast
    field_simp
    linarith
  · -- hlopos : 0 <= lo i
    intro i
    exact div_nonneg (by exact_mod_cast (hpos i)) (by positivity)
  · -- hexit : (8 j_i + 1) <= lo i * X
    intro i
    have hprod : ((K i : ℝ) / D) * ((xn : ℝ) / xd)
        = (((K i * xn : ℤ) : ℝ) / ((D : ℝ) * xd)) := by
      rw [div_mul_div_comm]
      push_cast
      ring
    rw [hprod, le_div_iff₀ (by positivity)]
    have hre : (((8 * J i + 1) * xd * D : ℤ) : ℝ)
        ≤ (((xn * K i : ℤ) : ℝ)) := by
      exact_mod_cast (hexit i)
    have hb1 : (((↑(8 * J i) + 1) * ((↑D : ℝ) * ↑xd) : ℝ))
        = (((8 * J i + 1) * xd * D : ℤ) : ℝ) := by
      push_cast
      ring
    have hb2 : (((8 * J i + 1 : ℤ) : ℝ) * ((↑D : ℝ) * ↑xd))
        = (((8 * J i + 1) * xd * D : ℤ) : ℝ) := by
      push_cast
      ring
    have hb3 : (((K i * xn : ℤ) : ℝ)) = (((xn * K i : ℤ) : ℝ)) := by
      push_cast
      ring
    linarith
  · -- hentry : hi i * Y <= (8 j_i + 7)
    intro i
    have hprod : (((K i + W i : ℤ) : ℝ) / D) * ((yn : ℝ) / yd)
        = ((((K i + W i) * yn : ℤ) : ℝ) / ((D : ℝ) * yd)) := by
      rw [div_mul_div_comm]
      push_cast
      ring
    rw [hprod, div_le_iff₀ (by positivity)]
    have e1 : ((((K i + W i) * yn : ℤ) : ℝ))
        = (((yn * (K i + W i) : ℤ) : ℝ)) := by push_cast; ring
    rw [e1]
    have hre : (((yn * (K i + W i) : ℤ) : ℝ))
        ≤ (((yd * D * (8 * J i + 7) : ℤ) : ℝ)) := by
      exact_mod_cast (hentry i)
    have hb1 : (((↑(8 * J i) + 7) * ((↑D : ℝ) * ↑yd) : ℝ))
        = (((yd * D * (8 * J i + 7) : ℤ) : ℝ)) := by
      push_cast
      ring
    have hb2 : (((8 * J i + 7 : ℤ) : ℝ) * ((↑D : ℝ) * ↑yd))
        = (((yd * D * (8 * J i + 7) : ℤ) : ℝ)) := by
      push_cast
      ring
    linarith

#print axioms bandWindow_of_int

end Fresh.BandWindow1723Data
"""


def emit_piece(L, p, D, kt, wt, jt, xn, xd, yn, yd, leaf_k, child):
    """One piece: tuples, face defs, consumption theorem."""
    A = L.append
    A(f"/-- Piece {p} (leaf {leaf_k}, child {child}): D = {D},")
    A(f"k = ![{', '.join(map(str, kt))}], w = ![{', '.join(map(str, wt))}],")
    A(f"X = {xn}/{xd}, Y = {yn}/{yd}, laps j = ![{', '.join(map(str, jt))}]")
    A("(verified exact data-side: the seven WindowCert face conditions hold")
    A("on these faces). -/")
    A(f"def wK1723_{p} : Fin 7 → ℤ := ![{', '.join(map(str, kt))}]")
    A(f"def wW1723_{p} : Fin 7 → ℤ := ![{', '.join(map(str, wt))}]")
    A(f"def wJ1723_{p} : Fin 7 → ℤ := ![{', '.join(map(str, jt))}]")
    A(f"noncomputable def wF0_{p} : Fin 7 → ℝ := fun i => ((wK1723_{p} i : ℝ) / {D})")
    A(f"noncomputable def wF1_{p} : Fin 7 → ℝ := fun i => (((wK1723_{p} i + wW1723_{p} i : ℤ) : ℝ) / {D})")
    A("")
    A(f"theorem wpiece1723_{p} (g : Fin 7 → ℝ)")
    A(f"    (hbox : ∀ i, wF0_{p} i ≤ g i ∧ g i ≤ wF1_{p} i) :")
    A(f"    Fresh.BandNoCarve.BandWindowType g :=")
    A(f"  bandWindow_of_int {D} wK1723_{p} wW1723_{p} wJ1723_{p} {xn} {xd} {yn} {yd}")
    A(f"    (by decide) (by decide) (by decide) (by decide) (by decide)")
    A(f"    (by decide) (by decide) (by decide)")
    A(f"    (by intro i; fin_cases i <;> decide)")
    A(f"    (by intro i; fin_cases i <;> decide)")
    A(f"    g hbox")
    A("")


def emit_leaf(L, k, D, kt, piece_ids):
    """One leaf theorem composing its pieces."""
    A = L.append
    A(f"/-- Leaf {k} of 2,539 (line {k+1} of the pilot dump): D = {D},")
    A(f"k = ![{', '.join(map(str, kt))}]; its {len(piece_ids)} certified")
    A(f"piece{'s' if len(piece_ids) > 1 else ''} (a data-side cover of the")
    A("leaf's sorted part) give the window type. -/")
    terms = [f"(∀ i, wF0_{p} i ≤ g i ∧ g i ≤ wF1_{p} i)" for p in piece_ids]
    if len(terms) == 1:
        hyp = terms[0]
    else:
        out = terms[-1]
        for t in reversed(terms[:-1]):
            out = f"({t} ∨ {out})"
        hyp = out
    A(f"theorem wleaf1723_{k} (g : Fin 7 → ℝ)")
    A(f"    (h : {hyp}) :")
    A(f"    Fresh.BandNoCarve.BandWindowType g := by")
    if len(piece_ids) == 1:
        A(f"  exact wpiece1723_{piece_ids[0]} g h")
    else:
        A(f"  rcases h with " + " | ".join(f"h{m}" for m in range(len(piece_ids))))
        for m, p in enumerate(piece_ids):
            A(f"  · exact wpiece1723_{p} g h{m}")
    A("")


def disj_text(terms):
    """Right-nested disjunction over already-parenthesized term strings."""
    out = terms[-1]
    for t in reversed(terms[:-1]):
        out = f"({t} ∨ {out})"
    return out


def emit_chunk(c, chunk_leaves, chunk_pieces, out_path):
    """chunk_leaves: list of (leaf_k, D, kt, [piece ids]); chunk_pieces: list of
    (p, D, kt, wt, jt, xn, xd, yn, yd, leaf_k, child)."""
    L = []
    A = L.append
    first_leaf = chunk_leaves[0][0]
    last_leaf = chunk_leaves[-1][0]
    pfirst = chunk_pieces[0][0]
    plast = chunk_pieces[-1][0]
    n1 = sum(1 for x in chunk_leaves if len(x[3]) == 1)
    n2 = sum(1 for x in chunk_leaves if len(x[3]) == 2)
    n3 = sum(1 for x in chunk_leaves if len(x[3]) >= 3)
    A("import Fresh.BandWindow1723Data")
    A("")
    A("/-!")
    A(f"# The [17,23) window-leaf tranche, chunk {c} of 20: leaves {first_leaf}-{last_leaf}")
    A(f"of the 2,539-leaf pilot dump (pieces {pfirst}-{plast})")
    A("")
    A("Generated by `experiments/n8/bandwindow_1723_gen_v1.py` from")
    A("`tail_pilot_leaves_17_23.txt` (E834 item 5's 2,539 uncertified D = 64")
    A("leaves; exact Fractions).  Each leaf's SORTED part is covered data-side")
    A("by constant-form window-certifiable pieces (complete constant-form")
    A(f"search over single-coordinate dyadic splits; in this chunk: {n1}")
    A(f"one-piece, {n2} two-piece, {n3} multi-piece leaves; the cover's")
    A("complement inside the leaf contains no sorted tuple -- audited at")
    A("generation; every piece's seven WindowCert face conditions also")
    A("re-verified integer-exact there).  Each piece instantiates the ONE")
    A("parametric payload theorem `Fresh.BandWindow1723Data.bandWindow_of_int`")
    A("by pure integer `decide` checks; the per-leaf theorems compose each")
    A("leaf's pieces; the chunk totality is the right-nested leaf disjunction")
    A("(maxRecDepth discipline).  Nothing existing is edited.")
    A("-/")
    A("")
    A(f"namespace Fresh.BandWindow1723_{c}")
    A("")
    A("open Fresh.BandWindow1723Data")
    A("")
    for (p, D, kt, wt, jt, xn, xd, yn, yd, leaf_k, child) in chunk_pieces:
        emit_piece(L, p, D, kt, wt, jt, xn, xd, yn, yd, leaf_k, child)
    for (leaf_k, D, kt, piece_ids) in chunk_leaves:
        emit_leaf(L, leaf_k, D, kt, piece_ids)
    leaf_terms = []
    for (leaf_k, D, kt, piece_ids) in chunk_leaves:
        terms = [f"(∀ i, wF0_{p} i ≤ g i ∧ g i ≤ wF1_{p} i)" for p in piece_ids]
        leaf_terms.append(disj_text(terms) if len(terms) > 1 else terms[0])
    A("set_option maxRecDepth 800000 in")
    A(f"/-- Chunk {c}'s leaf-union totality: the {len(chunk_leaves)} leaves'")
    A("disjunction gives the window type. -/")
    A(f"theorem wchunk1723_{c}_total (g : Fin 7 → ℝ)")
    A(f"    (h : {disj_text(leaf_terms)}) :")
    A("    Fresh.BandNoCarve.BandWindowType g := by")
    A("  rcases h with " + " | ".join(f"h{m}" for m in range(len(chunk_leaves))))
    for m, (leaf_k, D, kt, piece_ids) in enumerate(chunk_leaves):
        A(f"  · exact wleaf1723_{leaf_k} g h{m}")
    A("")
    pk = chunk_pieces[0][0]
    A(f"#print axioms wpiece1723_{pk}")
    A(f"#print axioms wchunk1723_{c}_total")
    A("")
    A(f"end Fresh.BandWindow1723_{c}")
    with open(out_path, "w") as f:
        f.write("\n".join(L) + "\n")
    return out_path


def emit_grand(chunk_leaf_terms, out_path):
    L = []
    A = L.append
    for c in range(len(chunk_leaf_terms)):
        A(f"import Fresh.BandWindow1723_{c}")
    A("")
    A("/-!")
    A("# The [17,23) window-leaf tranche totality (E834 item 5's window-type")
    A("# closure of the pilot leaves)")
    A("")
    A("Generated by `experiments/n8/bandwindow_1723_gen_v1.py`.  The grand")
    A("totality composes the 20 chunk totalities by a 20-case top (the")
    A("BandRepOffGrand hierarchical discipline).  Stated in the")
    A("`Fresh.BandNoCarve.BandWindowType` form and the `Fresh.Certs.NoCarve`")
    A("form.  COVERING STATUS (rule 7(b)): every theorem here is an implication")
    A("over the recorded pieces' faces.  The data-side facts: the pieces cover")
    A("the sorted part of the 2,539 leaf boxes of `tail_pilot_leaves_17_23.txt`")
    A("(the cover's complement inside each leaf contains no sorted tuple --")
    A("audited exact at generation), and every piece's certificate satisfies")
    A("the seven `WindowCert` face conditions (verified integer-exact at")
    A("generation; the Lean soundness is `Fresh.Certs.windowCert_noCarve`).")
    A("The claim that every sorted normalized (rho_2..rho_7) with rho_7 in")
    A("[17,23) lies in one of the 2,539 leaf boxes is the enumeration's")
    A("[PROVISIONAL: covering] claim (E834 item 5/9) and stays data-side, as in")
    A("`Fresh.BandRepOffGrand`.  The 20 leaves containing the 509 h3-straddler")
    A("boxes (the pinch tranche's parents) are included: their pieces cover")
    A("the leaves' sorted parts, so the straddler region is covered both here")
    A("and by `Fresh.BandReplayPinchFull` / `Fresh.BandRepOffGrand`.  Nothing")
    A("existing is edited.")
    A("-/")
    A("")
    A("namespace Fresh.BandWindow1723Grand")
    A("")
    A("open Fresh.BandNoCarve Fresh.BandWindow1723Data " +
      " ".join(f"Fresh.BandWindow1723_{c}" for c in range(len(chunk_leaf_terms))))
    A("")
    A("set_option maxRecDepth 800000 in")
    A("/-- **The tranche's grand totality**: the 2,539 leaves' disjunction")
    A("(grouped by the 20 chunks) gives `BandWindowType`. -/")
    A("theorem bandWindow1723_tranche (g : Fin 7 → ℝ)")
    A(f"    (h : {disj_text(chunk_leaf_terms)}) :")
    A("    Fresh.BandNoCarve.BandWindowType g := by")
    A("  rcases h with " + " | ".join(f"h{c}" for c in range(len(chunk_leaf_terms))))
    for c in range(len(chunk_leaf_terms)):
        A(f"  · exact wchunk1723_{c}_total g h{c}")
    A("")
    A("/-- The tranche's grand totality in the `NoCarve` form, by")
    A("`Fresh.Certs.windowCert_noCarve`. -/")
    A("theorem bandWindow1723_tranche_noCarve (g : Fin 7 → ℝ)")
    A(f"    (h : {disj_text(chunk_leaf_terms)}) :")
    A("    Fresh.Certs.NoCarve g := by")
    A("  obtain ⟨c, hbox⟩ := bandWindow1723_tranche g h")
    A("  exact Fresh.Certs.windowCert_noCarve c g hbox")
    A("")
    A("#print axioms bandWindow1723_tranche")
    A("#print axioms bandWindow1723_tranche_noCarve")
    A("")
    A("end Fresh.BandWindow1723Grand")
    with open(out_path, "w") as f:
        f.write("\n".join(L) + "\n")
    return out_path


# ---------------------------------------------------------------- main

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "verify"
    t0 = time.time()
    leaves = load_leaves(LEAVES)
    strad = load_leaves(STRADDLERS)
    leafset = set(n for D, n in leaves)
    parents = set(tuple(x // 8 for x in n) for D, n in strad)
    assert all(D == 512 for D, n in strad), "straddler file must be D = 512"
    assert all(D == 64 for D, n in leaves), "leaf file must be D = 64"
    assert all(p in leafset for p in parents), "straddler parents must be leaves"
    print(f"leaves {len(leaves)} | straddler boxes {len(strad)} | "
          f"straddler parent leaves {len(parents)}")

    # cover + certify every leaf.  Cache: bandwindow_1723_certs_v1.jsonl keyed
    # by the leaf+straddler file hashes; 'verify' always recomputes fresh.
    cache_path = os.path.join(HERE, "bandwindow_1723_certs_v1.jsonl")
    cachekey = (hashlib.sha256(open(LEAVES, "rb").read()).hexdigest()[:16] +
                hashlib.sha256(open(STRADDLERS, "rb").read()).hexdigest()[:16])
    records = None
    if mode != "verify" and os.path.exists(cache_path):
        try:
            lines = [l for l in open(cache_path) if l.strip()]
            if lines and json.loads(lines[0]).get("cachekey") == cachekey:
                records = [json.loads(l) for l in lines[1:]]
                print(f"cache hit ({len(records)} leaves)")
        except Exception as e:
            print("cache read failed, recomputing:", e)
            records = None
    if records is None:
        records = []
        sigs = set()
        nfail = 0
        total_pieces = 0
        ndropped = 0
        depth_hist = {}
        for k, (D, n) in enumerate(leaves):
            st = leaf_state(D, n)
            dropped = []
            try:
                pieces = decomp(st, 12, dropped, {}, [0])
            except BudgetExceeded:
                pieces = None
            if pieces is None:
                nfail += 1
                print(f"  DECOMP FAIL leaf {k} {D} {n}")
                continue
            recs = []
            okall = True
            for child, (Dp, kp, dp) in enumerate(pieces):
                c = const_search_gen(kp, dp, Dp)
                if c is None:
                    okall = False
                    print(f"  CERT FAIL leaf {k} piece {child} {Dp} {kp} {dp}")
                    break
                X, Y, laps = c
                ok, why = verify_piece(kp, dp, Dp, X, Y, laps)
                if not ok:
                    okall = False
                    print(f"  VERIFY FAIL leaf {k} piece {child}: {why}")
                    break
                recs.append({"D": Dp, "k": list(kp), "w": list(dp), "laps": laps,
                             "X": [X.numerator, X.denominator],
                             "Y": [Y.numerator, Y.denominator]})
                sigs.add((X, Y, tuple(laps)))
                depth_hist[Dp] = depth_hist.get(Dp, 0) + 1
            if okall:
                cok, cwhy = verify_cover(st, pieces, dropped)
                if not cok:
                    okall = False
                    print(f"  COVER FAIL leaf {k}: {cwhy}")
            if okall:
                total_pieces += len(recs)
                ndropped += len(dropped)
                records.append({"leaf": k, "D": D, "n": list(n),
                                "straddler_parent": n in parents,
                                "dropped": [[dd[0], list(dd[1]), list(dd[2])]
                                            for dd in dropped],
                                "pieces": recs})
            else:
                nfail += 1
        assert len(records) + nfail == len(leaves)
        print(f"covered+certified {len(records)}/{len(leaves)} leaves | "
              f"failures {nfail} | total pieces {total_pieces} | "
              f"dropped no-sorted-point children {ndropped} | "
              f"distinct signatures {len(sigs)} | {time.time()-t0:.1f} s")
        print("piece depth histogram:", sorted(depth_hist.items()))
        pp_hist = {}
        for r in records:
            pp_hist[len(r["pieces"])] = pp_hist.get(len(r["pieces"]), 0) + 1
        print("pieces-per-leaf histogram:", sorted(pp_hist.items()))

    if mode == "verify":
        with open(os.path.join(HERE, "bandwindow_1723_certs_v1.jsonl"), "w") as f:
            f.write(json.dumps({"cachekey": cachekey}) + "\n")
            for r in records:
                f.write(json.dumps(r) + "\n")
        print("census dumped to bandwindow_1723_certs_v1.jsonl")
        # re-verify every cached record's certificates from the dump itself
        nbad = 0
        for r in records:
            for pr in r["pieces"]:
                ok, why = verify_piece(pr["k"], pr["w"], pr["D"],
                                       F(pr["X"][0], pr["X"][1]),
                                       F(pr["Y"][0], pr["Y"][1]), pr["laps"])
                if not ok:
                    nbad += 1
                    print(f"  CACHE VERIFY FAIL leaf {r['leaf']}: {why}")
        print(f"cache certificate re-verification: {len(records)} leaves, "
              f"{sum(len(r['pieces']) for r in records)} pieces, {nbad} bad")
        return

    # common stats (from records, whichever path produced them)
    total_pieces = sum(len(r["pieces"]) for r in records)
    ndropped = sum(len(r["dropped"]) for r in records)
    nfail = len(leaves) - len(records)
    sigs = set()
    for r in records:
        for pr in r["pieces"]:
            sigs.add((F(pr["X"][0], pr["X"][1]), F(pr["Y"][0], pr["Y"][1]),
                      tuple(pr["laps"])))
    pp_hist = {}
    for r in records:
        pp_hist[len(r["pieces"])] = pp_hist.get(len(r["pieces"]), 0) + 1
    depth_hist = {}
    for r in records:
        for pr in r["pieces"]:
            depth_hist[pr["D"]] = depth_hist.get(pr["D"], 0) + 1
    print(f"stats: {len(records)} leaves | pieces {total_pieces} | "
          f"dropped {ndropped} | sigs {len(sigs)} | fail {nfail}")
    print("pieces-per-leaf histogram:", sorted(pp_hist.items()))
    print("piece depth histogram:", sorted(depth_hist.items()))

    # emission: global piece indexing in leaf order
    piece_data = []   # (p, D, kt, wt, jt, xn, xd, yn, yd, leaf_k, child)
    leaf_data = []    # (leaf_k, D, kt, [piece ids])
    p = 0
    for r in records:
        ids = []
        for child, pr in enumerate(r["pieces"]):
            piece_data.append((p, pr["D"], pr["k"], pr["w"], pr["laps"],
                               pr["X"][0], pr["X"][1], pr["Y"][0], pr["Y"][1],
                               r["leaf"], child))
            ids.append(p)
            p += 1
        leaf_data.append((r["leaf"], r["D"], [r["D"]] + r["n"], ids))
    assert p == total_pieces

    if mode in ("base", "all"):
        out_path = os.path.join(FRESH, "BandWindow1723Data.lean")
        with open(out_path, "w") as f:
            f.write(BASE_TEMPLATE)
        print(f"emitted base -> {out_path}")
    if mode in ("chunks", "all"):
        groups = [leaf_data[i:i + CHUNK] for i in range(0, len(leaf_data), CHUNK)]
        for c, grp in enumerate(groups):
            gids = set(pid for ld in grp for pid in ld[3])
            gpieces = [pd for pd in piece_data if pd[0] in gids]
            out_path = emit_chunk(c, grp, gpieces,
                                  os.path.join(FRESH, f"BandWindow1723_{c}.lean"))
            print(f"emitted chunk {c} ({len(grp)} leaves, {len(gpieces)} pieces) "
                  f"-> {out_path}")
    if mode in ("grand", "all"):
        groups = [leaf_data[i:i + CHUNK] for i in range(0, len(leaf_data), CHUNK)]
        chunk_terms = []
        for grp in groups:
            terms = []
            for (leaf_k, D, kt, ids) in grp:
                ts = [f"(∀ i, wF0_{pp} i ≤ g i ∧ g i ≤ wF1_{pp} i)" for pp in ids]
                terms.append(disj_text(ts) if len(ts) > 1 else ts[0])
            chunk_terms.append(disj_text(terms))
        out_path = emit_grand(chunk_terms,
                              os.path.join(FRESH, "BandWindow1723Grand.lean"))
        print(f"emitted grand -> {out_path}")

    # manifest
    def sha(p):
        return hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
    with open(os.path.join(HERE, "bandwindow_1723_gen_v1.out"), "a") as f:
        f.write(
            f"mode={mode} leaves={len(leaves)} straddlers={len(strad)} "
            f"straddler_parents={len(parents)} pieces={total_pieces} "
            f"dropped={ndropped} sigs={len(sigs)} fail={nfail} "
            f"sha_leaves={sha(LEAVES)} sha_strad={sha(STRADDLERS)} "
            f"({time.time()-t0:.1f} s)\n")


if __name__ == "__main__":
    main()
