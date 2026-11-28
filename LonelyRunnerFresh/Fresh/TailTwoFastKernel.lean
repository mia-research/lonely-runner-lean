import Fresh.TailWidthCert
import Fresh.TailSlowWidthKernel
import Fresh.FastGaps
import Fresh.TailCellSeparation
import Fresh.TailW.twofast.Slice01
import Fresh.TailW.twofast.Slice02
import Fresh.TailW.twofast.Slice03
import Fresh.TailW.twofast.Slice04
import Fresh.TailW.twofast.Slice05
import Fresh.TailW.twofast.Slice06
import Fresh.TailW.twofast.Slice07
import Fresh.TailW.twofast.Slice08
import Fresh.TailW.twofast.Slice09
import Fresh.TailW.twofast.Slice10
import Fresh.TailW.twofast.Slice11
import Fresh.TailW.twofast.Slice12
import Fresh.TailW.twofast.Slice13
import Fresh.TailW.twofast.Slice14
import Fresh.TailW.twofast.Slice15
import Fresh.TailW.twofast.Slice16
import Fresh.TailW.twofast.Slice17
import Fresh.TailW.twofast.Slice18
import Fresh.TailW.twofast.Slice19
import Fresh.TailW.twofast.Slice20
import Fresh.TailW.twofast.Slice21
import Fresh.TailW.twofast.Slice22
import Fresh.TailW.twofast.Slice23
import Fresh.TailW.twofast.Slice24
import Fresh.TailW.twofast.Slice25
import Fresh.TailW.twofast.Slice26
import Fresh.TailW.threefast.Slice01
import Fresh.TailW.threefast.Slice02
import Fresh.TailW.threefast.Slice03
import Fresh.TailW.threefast.Slice04
import Fresh.TailW.threefast.Slice05
import Fresh.TailW.threefast.Slice06
import Fresh.TailW.threefast.Slice07
import Fresh.TailW.threefast.Slice08
import Fresh.TailW.threefast.Slice09
import Fresh.TailW.threefast.Slice10
import Fresh.TailW.threefast.Slice11
import Fresh.TailW.threefast.Slice12
import Fresh.TailW.threefast.Slice13
import Fresh.TailW.threefast.Slice14
import Fresh.TailW.threefast.Slice15
import Fresh.TailW.threefast.Slice16
import Fresh.TailW.threefast.Slice17
import Fresh.TailW.threefast.Slice18
import Fresh.TailW.threefast.Slice19
import Fresh.TailW.threefast.Slice20
import Fresh.TailW.threefast.Slice21
import Fresh.TailW.threefast.Slice22
import Fresh.TailW.threefast.Slice23
import Fresh.TailW.threefast.Slice24
import Fresh.TailW.threefast.Slice25
import Fresh.TailW.threefast.Slice26

/-!
# The two padded width checks without the compiler-trust pathway (E984)

Written 2026-11-28.  New file; nothing existing is edited.  The four width checks of
E927 (`TailSlowWidth.lean` and `TailTwoFast.lean`) rest on `checkFirstWith` searches
proved by `native_decide`; this file replaces the two checks `TailTwoFast.lean` consumes
(`twoFastWidthCheck`, `paddedWidthCover 1 10`; `threeFastWidthCheck`,
`paddedWidthCover 2 6`) by the kernel-checked certificates of `Fresh.TailWidthCert`
(slices `Fresh.TailW.twofast` and `Fresh.TailW.threefast`), and restates
`retainedCell_of_twoFast_check`, `bandClearPoint_of_twoFast`,
`bandClearPoint_of_twoFast_or_large_core`, `bandClearPoint_of_threeFast`,
`bandClearPoint_of_threeFast_ge60` and `bandClearPoint_above51_of_retained_residual`
over them; the proofs are those, copied, with the cell-level lemmas
(`bandClearPoint_of_twoFast_cell`, the `FastGaps` gap bounds) unchanged.

Grades: [L; PROVISIONAL: covering], as for the originals: the root boxes cover the
strip (`roots_cover`) and each leaf's cell is wide and slow-clear.  The claim supported
is the covering step of the tail route, as before.
-/

namespace Fresh.TailTwoFastKernel

open Fresh Fresh.TailStrip49 Fresh.TailStrip49Cert Set
open Fresh.TailWidthCert Fresh.TailWidthCert.TailW.twofast Fresh.TailWidthCert.TailW.threefast

theorem allSlicesTwoFast :
    ∀ a, 1 ≤ a → a ≤ 26 → ∀ t ∈ rootTuples a, WidthOK 1 17 10 (rootOf t) := by
  intro a h1 h2
  interval_cases a
  exacts [twofast_slice01, twofast_slice02, twofast_slice03, twofast_slice04,
    twofast_slice05, twofast_slice06, twofast_slice07, twofast_slice08, twofast_slice09,
    twofast_slice10, twofast_slice11, twofast_slice12, twofast_slice13, twofast_slice14,
    twofast_slice15, twofast_slice16, twofast_slice17, twofast_slice18, twofast_slice19,
    twofast_slice20, twofast_slice21, twofast_slice22, twofast_slice23, twofast_slice24,
    twofast_slice25, twofast_slice26]

theorem allSlicesThreeFast :
    ∀ a, 1 ≤ a → a ≤ 26 → ∀ t ∈ rootTuples a, WidthOK 2 17 6 (rootOf t) := by
  intro a h1 h2
  interval_cases a
  exacts [threefast_slice01, threefast_slice02, threefast_slice03, threefast_slice04,
    threefast_slice05, threefast_slice06, threefast_slice07, threefast_slice08,
    threefast_slice09, threefast_slice10, threefast_slice11, threefast_slice12,
    threefast_slice13, threefast_slice14, threefast_slice15, threefast_slice16,
    threefast_slice17, threefast_slice18, threefast_slice19, threefast_slice20,
    threefast_slice21, threefast_slice22, threefast_slice23, threefast_slice24,
    threefast_slice25, threefast_slice26]

/-- Both leading readings clear within a retained cell once its length in
scaled time is at least `4 / g 5`.  (`TailTwoFast.bandClearPoint_of_twoFast_cell`,
copied; no search enters its proof.) -/
theorem bandClearPoint_of_twoFast_cell {g : Fin 7 → ℝ} {L U : ℝ}
    (ordered : Monotone g) (fast : 0 < g 5)
    (window : InBandCell L U) (width : 4 / g 5 ≤ U-L)
    (slow : ∀ j : Fin 7, j.val < 5 → ∀ R ∈ Icc L U,
      (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    Fresh.BandNoCarve.BandClearPoint g := by
  have orderFast : g 5 ≤ g 6 := ordered (by decide)
  obtain ⟨t,htL,htU,hpair⟩ := Fresh.FastGaps.pair_gap_half fast orderFast (L/8)
  have hrL : L ≤ 8*t := by linarith
  have hrU : 8*t ≤ U := by
    have hscale : 8 * (1 / (2 * g 5)) = 4 / g 5 := by ring
    linarith
  refine ⟨8*t,window.1.trans hrL,hrU.trans window.2.2.1,
    window.2.2.2.imp (hrU.trans ·) (·.trans hrL),fun j => ?_⟩
  have htime : 8*t/8 = t := by ring
  rw [htime]
  by_cases hj : j.val < 5
  · simpa only [htime] using slow j hj (8*t) ⟨hrL,hrU⟩
  · have hj' : j = 5 ∨ j = 6 := by
      have hval : j.val = 5 ∨ j.val = 6 := by omega
      simpa only [Fin.ext_iff] using hval
    rcases hj' with rfl | rfl
    · exact hpair _ (by simp)
    · exact hpair _ (by simp)

/-- [L; PROVISIONAL: covering] `TailTwoFast.retainedCell_of_twoFast_check` without the
compiler-trust pathway: a certificate for the five slow readings, before either fast
reading is appended. -/
theorem retainedCell_of_twoFast_kernel
    (g : Fin 7 → ℝ) (pin : g 0 = 1) (ordered : Monotone g) (hcap : g 4 ≤ 17) :
    ∃ L U : ℝ, InBandCell L U ∧ (1/10 : ℝ) ≤ U-L ∧
      ∀ j : Fin 7, j.val < 5 → ∀ R ∈ Icc L U, (1/8 : ℝ) ≤ distInt (g j * (R/8)) := by
  let f : Fin 7 → ℝ := ![1,1,g 1,g 2,g 3,g 4,g 6]
  have hf : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact le_rfl
    · change 1 ≤ g 1
      rw [← pin]
      exact ordered (by decide)
    · exact ordered (show (1 : Fin 7) ≤ 2 by decide)
    · exact ordered (show (2 : Fin 7) ≤ 3 by decide)
    · exact ordered (show (3 : Fin 7) ≤ 4 by decide)
    · exact ordered (show (4 : Fin 7) ≤ 6 by decide)
  have hf5 : f 5 ≤ 17 := hcap
  obtain ⟨L,U,hW,hwid,hcl⟩ := widthCells_of_slices (by decide) (by decide) (by decide)
    allSlicesTwoFast f rfl hf (by intro i hi; fin_cases i <;>
      first | rfl | (norm_num at hi)) hf5
  refine ⟨L,U,hW,hwid,fun j hj R hR => ?_⟩
  fin_cases j
  · simpa [f, pin] using hcl 0 (by decide) R hR
  · exact hcl 2 (by decide) R hR
  · exact hcl 3 (by decide) R hR
  · exact hcl 4 (by decide) R hR
  · exact hcl 5 (by decide) R hR
  · norm_num at hj
  · norm_num at hj

/-- [L; PROVISIONAL: covering] `TailTwoFast.bandClearPoint_of_twoFast` without the
compiler-trust pathway: if the fifth reading is at most 17, both leading readings can be
arbitrarily large once the smaller reaches 40. -/
theorem bandClearPoint_of_twoFast_kernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 4 ≤ 17) (fast : 40 ≤ g 5) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L,U,window,width,slow⟩ := retainedCell_of_twoFast_kernel g pin ordered cap
  have hpos : 0 < g 5 := by linarith
  have hwidth : 4 / g 5 ≤ (1/10 : ℝ) := (div_le_iff₀ hpos).2 (by linarith)
  exact bandClearPoint_of_twoFast_cell ordered hpos window (hwidth.trans width) slow

/-- Once the smaller of the two leading readings reaches 40, the only remaining inputs in
that sector have three readings above 17.  (`TailTwoFast.bandClearPoint_of_twoFast_or_large_core`,
copied over the kernel restatement.) -/
theorem bandClearPoint_of_twoFast_or_large_core_kernel
    (largeCore : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 40 ≤ g 5 →
      17 < g 4 → Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 40 ≤ g 5) :
    Fresh.BandNoCarve.BandClearPoint g := by
  by_cases cap : g 4 ≤ 17
  · exact bandClearPoint_of_twoFast_kernel pin ordered cap fast
  · exact largeCore g pin ordered fast (lt_of_not_ge cap)

/-- [L; PROVISIONAL: covering] `TailTwoFast.bandClearPoint_of_threeFast` without the
compiler-trust pathway: four capped slow readings retain a cell of scaled width at
least `1/6`; the three leading rates enter only through their joint gap bound. -/
theorem bandClearPoint_of_threeFast_kernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 3 ≤ 17)
    (fast : 0 < g 4) (width : 8 / g 5 + 2 / g 4 ≤ (1/6 : ℝ)) :
    Fresh.BandNoCarve.BandClearPoint g := by
  let f : Fin 7 → ℝ := ![1,1,1,g 1,g 2,g 3,g 6]
  have orderedF : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · change 1 ≤ g 1
      rw [← pin]
      exact ordered (by decide)
    · exact ordered (show (1 : Fin 7) ≤ 2 by decide)
    · exact ordered (show (2 : Fin 7) ≤ 3 by decide)
    · exact ordered (show (3 : Fin 7) ≤ 6 by decide)
  obtain ⟨L,U,window,wide,slow⟩ := widthCells_of_slices (by decide) (by decide)
    (by decide) allSlicesThreeFast f rfl orderedF
    (by intro i hi; fin_cases i <;> first | rfl | (norm_num at hi)) cap
  obtain ⟨t,htL,htU,clear⟩ := Fresh.FastGaps.triple_gap fast
    (ordered (show (4 : Fin 7) ≤ 5 by decide))
    (ordered (show (5 : Fin 7) ≤ 6 by decide)) (L/8)
  have hrL : L ≤ 8*t := by linarith
  have hrU : 8*t ≤ U := by
    have hscale : 8 * (1 / g 5 + 1 / (4 * g 4)) = 8 / g 5 + 2 / g 4 := by ring
    linarith
  refine ⟨8*t,window.1.trans hrL,hrU.trans window.2.2.1,
    window.2.2.2.imp (hrU.trans ·) (·.trans hrL),fun j => ?_⟩
  have htime : 8*t/8 = t := by ring
  fin_cases j
  · simpa [f, pin] using slow 0 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 3 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 4 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 5 (by decide) (8*t) ⟨hrL,hrU⟩
  · rw [htime]
    exact clear (g 4) (by simp)
  · rw [htime]
    exact clear (g 5) (by simp)
  · rw [htime]
    exact clear (g 6) (by simp)

/-- A single cutoff suffices when all three leading readings are large.
(`TailTwoFast.bandClearPoint_of_threeFast_ge60`, copied over the kernel restatement.) -/
theorem bandClearPoint_of_threeFast_ge60_kernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 3 ≤ 17)
    (fast : 60 ≤ g 4) : Fresh.BandNoCarve.BandClearPoint g := by
  have orderFast : g 4 ≤ g 5 := ordered (by decide)
  have ha : 0 < g 4 := by linarith
  have hb := ha.trans_le orderFast
  have ha' : 2 / g 4 ≤ (2/60 : ℝ) := (div_le_iff₀ ha).2 (by linarith)
  have hb' : 8 / g 5 ≤ (8/60 : ℝ) := (div_le_iff₀ hb).2 (by linarith)
  exact bandClearPoint_of_threeFast_kernel pin ordered cap ha (by linarith)

/-- [L; PROVISIONAL: covering] `TailTwoFast.bandClearPoint_above51_of_retained_residual`
without the compiler-trust pathway: above 51, a remaining arrangement must survive the
retained-cell tests; the cap at 51 bounds the last reading in the capped branch. -/
theorem bandClearPoint_above51_of_retained_residual_kernel
    (residual : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 51 < g 6 →
      17 < g 5 → (g 5 ≤ 51 → g 6 < 128) →
      (g 4 ≤ 17 → g 5 < 40) →
      (g 3 ≤ 17 → (1/6 : ℝ) < 8 / g 5 + 2 / g 4) →
      (∃ j, j ≠ 6 ∧ 1/1000 < |g j - Fresh.TailStrip49.narrowCore j|) →
      Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 51 < g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  apply Fresh.TailSlowWidthKernel.bandClearPoint_above51_of_large_slow_kernel _ pin ordered fast
  intro f pinF orderedF fastF slowF
  by_cases cap51 : f 5 ≤ 51 ∧ 128 ≤ f 6
  · exact Fresh.TailSlowWidthKernel.bandClearPoint_of_slow_cap51_kernel pinF orderedF
      cap51.1 cap51.2
  by_cases pair : f 4 ≤ 17 ∧ 40 ≤ f 5
  · exact bandClearPoint_of_twoFast_kernel pinF orderedF pair.1 pair.2
  by_cases triple : f 3 ≤ 17 ∧ 8 / f 5 + 2 / f 4 ≤ (1/6 : ℝ)
  · have ha : 0 < f 4 := by
      have h := orderedF (show (0 : Fin 7) ≤ 4 by decide)
      linarith
    exact bandClearPoint_of_threeFast_kernel pinF orderedF triple.1 ha triple.2
  by_cases near : ∀ j, j ≠ 6 → |f j - Fresh.TailStrip49.narrowCore j| ≤ 1/1000
  · exact Fresh.TailStrip49.bandClearPoint_of_narrowCore near fastF.le
  push_neg at near
  exact residual f pinF orderedF fastF slowF
    (fun cap => lt_of_not_ge fun hf => cap51 ⟨cap, hf⟩)
    (fun cap => lt_of_not_ge fun hf => pair ⟨cap, hf⟩)
    (fun cap => lt_of_not_ge fun hw => triple ⟨cap, hw⟩) near

#print axioms allSlicesTwoFast
#print axioms allSlicesThreeFast
#print axioms retainedCell_of_twoFast_kernel
#print axioms bandClearPoint_of_twoFast_kernel
#print axioms bandClearPoint_of_twoFast_or_large_core_kernel
#print axioms bandClearPoint_of_threeFast_kernel
#print axioms bandClearPoint_of_threeFast_ge60_kernel
#print axioms bandClearPoint_above51_of_retained_residual_kernel

end Fresh.TailTwoFastKernel
