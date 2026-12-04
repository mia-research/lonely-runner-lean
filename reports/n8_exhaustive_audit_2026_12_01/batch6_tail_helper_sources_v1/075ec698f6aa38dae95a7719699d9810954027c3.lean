import Fresh.CascadeBlockGaps
import Fresh.TailSlowWidth
import Fresh.TailCellSeparation
import Fresh.TailCommonLap
import Fresh.TailBlockSplit
import Lean

namespace Fresh.TailStrip49

open Set

/-- Both leading readings clear within a retained cell once its length in
scaled time is at least `4 / g 5`. -/
theorem bandClearPoint_of_twoFast_cell {g : Fin 7 → ℝ} {L U : ℝ}
    (ordered : Monotone g) (fast : 0 < g 5)
    (window : InBandCell L U) (width : 4 / g 5 ≤ U-L)
    (slow : ∀ j : Fin 7, j.val < 5 → ∀ R ∈ Icc L U,
      (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    Fresh.BandNoCarve.BandClearPoint g := by
  have orderFast : g 5 ≤ g 6 := ordered (by decide)
  obtain ⟨t,htL,htU,hpair⟩ := Fresh.CascadeBlockGaps.pair_gap_half fast orderFast (L/8)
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

set_option maxHeartbeats 0 in
theorem twoFastWidthCheck :
    (List.range' 1 26).all (checkFirstWith twoFastWidthCover) = true := by
  native_decide

/-- [PROVISIONAL: covering] If the fifth reading is at most 17, both
leading readings can be arbitrarily large once the smaller reaches 40. -/
theorem bandClearPoint_of_twoFast {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 4 ≤ 17) (fast : 40 ≤ g 5) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L,U,window,width,slow⟩ := retainedCell_of_twoFast_check twoFastWidthCheck pin ordered cap
  have hpos : 0 < g 5 := by linarith
  have hwidth : 4 / g 5 ≤ (1/10 : ℝ) := (div_le_iff₀ hpos).2 (by linarith)
  exact bandClearPoint_of_twoFast_cell ordered hpos window (hwidth.trans width) slow

/-- Once the smaller of the two leading readings reaches 40, the only
remaining inputs in that sector have three readings above 17. -/
theorem bandClearPoint_of_twoFast_or_large_core
    (largeCore : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 40 ≤ g 5 →
      17 < g 4 → Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 40 ≤ g 5) :
    Fresh.BandNoCarve.BandClearPoint g := by
  by_cases cap : g 4 ≤ 17
  · exact bandClearPoint_of_twoFast pin ordered cap fast
  · exact largeCore g pin ordered fast (lt_of_not_ge cap)

/-- A retained four-reading cell absorbs a triple under either gap bound. -/
theorem bandClearPoint_of_threeFast_cell {g : Fin 7 → ℝ} {L U D : ℝ}
    (gap : Fresh.CascadeBlockGaps.ClearGap {g 4, g 5, g 6} D)
    (window : InBandCell L U) (width : 8*D ≤ U-L)
    (slow : ∀ j : Fin 7, j.val < 4 → ∀ R ∈ Icc L U,
      (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨t, htL, htU, clear⟩ := gap (L/8)
  have hrL : L ≤ 8*t := by linarith
  have hrU : 8*t ≤ U := by linarith
  refine ⟨8*t, window.1.trans hrL, hrU.trans window.2.2.1,
    window.2.2.2.imp (hrU.trans ·) (·.trans hrL), fun j => ?_⟩
  have htime : 8*t/8 = t := by ring
  fin_cases j
  · exact slow 0 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 1 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 2 (by decide) (8*t) ⟨hrL,hrU⟩
  · exact slow 3 (by decide) (8*t) ⟨hrL,hrU⟩
  · rw [htime]
    exact clear (g 4) (by simp)
  · rw [htime]
    exact clear (g 5) (by simp)
  · rw [htime]
    exact clear (g 6) (by simp)

set_option maxHeartbeats 0 in
theorem threeFastWidthCheck :
    (List.range' 1 26).all (checkFirstWith (paddedWidthCover 2 6)) = true := by
  native_decide

theorem retained_four_slow {cap den depth : ℕ}
    (checked : (List.range' 1 26).all (fun a =>
      checkFirstAtDepth (paddedCappedWidthCover cap 2 den) a depth) = true)
    (hden : 0 < den) {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hmax : g 3 ≤ 51) (hcap : g 3 ≤ cap) :
    ∃ L U : ℝ, InBandCell L U ∧ (1/(den : ℝ)) ≤ U-L ∧
      ∀ j : Fin 7, j.val < 4 → ∀ R ∈ Icc L U,
        (1/8 : ℝ) ≤ distInt (g j * (R/8)) := by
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
  obtain ⟨L,U,window,wide,slow⟩ :=
    retainedCell_of_paddedCappedWidth_check (f := f) checked
      hden rfl orderedF hmax hcap (by intro i hi; fin_cases i <;> first | rfl | (norm_num at hi))
  refine ⟨L,U,window,wide,?_⟩
  intro j hj R hR
  fin_cases j
  · simpa [f, pin] using slow 0 (by decide) R hR
  · exact slow 3 (by decide) R hR
  · exact slow 4 (by decide) R hR
  · exact slow 5 (by decide) R hR
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj

/-- Four capped slow readings retain a cell of scaled width at least `1/6`.
The three leading rates enter only through their joint gap bound. -/
theorem bandClearPoint_of_threeFast {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 3 ≤ 17)
    (fast : 0 < g 4) (width : 8 / g 5 + 2 / g 4 ≤ (1/6 : ℝ)) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L,U,window,wide,slow⟩ := retained_four_slow
    (cap := 17) (den := 6) (depth := 32) threeFastWidthCheck
    (by decide) pin ordered (cap.trans (by norm_num)) cap
  apply bandClearPoint_of_threeFast_cell (Fresh.CascadeBlockGaps.triple_gap fast
    (ordered (show (4 : Fin 7) ≤ 5 by decide))
    (ordered (show (5 : Fin 7) ≤ 6 by decide))) window _ slow
  · rw [show 8 * (1 / g 5 + 1 / (4 * g 4)) = 8 / g 5 + 2 / g 4 by ring]
    exact width.trans wide

/-- Append a triple with the weighted delay bound to any retained cell. -/
theorem bandClearPoint_of_threeFast_weighted {g : Fin 7 → ℝ} {L U : ℝ}
    (ordered : Monotone g) (fast : 0 < g 4)
    (window : InBandCell L U) (width : 2/g 4 + 4/g 5 + 8/g 6 ≤ U-L)
    (slow : ∀ j : Fin 7, j.val < 4 → ∀ R ∈ Icc L U,
      (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    Fresh.BandNoCarve.BandClearPoint g := by
  apply bandClearPoint_of_threeFast_cell (Fresh.CascadeBlockGaps.triple_gap_weighted fast
    (ordered (show (4 : Fin 7) ≤ 5 by decide))
    (ordered (show (5 : Fin 7) ≤ 6 by decide))) window _ slow
  · rw [show 8 * (1 / (4*g 4) + 2 / (4*g 5) + 4 / (4*g 6)) =
      2/g 4 + 4/g 5 + 8/g 6 by ring]
    exact width

/-- A single cutoff suffices when all three leading readings are large. -/
theorem bandClearPoint_of_threeFast_ge60 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 3 ≤ 17)
    (fast : 60 ≤ g 4) : Fresh.BandNoCarve.BandClearPoint g := by
  have orderFast : g 4 ≤ g 5 := ordered (by decide)
  have ha : 0 < g 4 := by linarith
  have hb := ha.trans_le orderFast
  have ha' : 2 / g 4 ≤ (2/60 : ℝ) := (div_le_iff₀ ha).2 (by linarith)
  have hb' : 8 / g 5 ≤ (8/60 : ℝ) := (div_le_iff₀ hb).2 (by linarith)
  exact bandClearPoint_of_threeFast pin ordered cap ha (by linarith)

/-- [PROVISIONAL: covering] Above 51, a remaining arrangement must survive the retained-cell
tests. The cap at 51 bounds the last reading in the capped branch. -/
theorem bandClearPoint_above51_of_retained_residual
    (residual : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 51 < g 6 →
      17 < g 5 → (g 5 ≤ 51 → g 6 < 128) →
      (g 4 ≤ 17 → g 5 < 40) →
      (g 3 ≤ 17 → (1/6 : ℝ) < 8 / g 5 + 2 / g 4) →
      (∃ j, j ≠ 6 ∧ 1/1000 < |g j - narrowCore j|) →
      (let k : ℤ := ⌈(g 6-7)/8⌉
       let start := (8*(k:ℝ)+1)/g 1
       7 < start ∨ 8*(k:ℝ)+7 < g 6*start) →
      (g 1 < 6 ∨ 2 < g 3-g 1 ∨ g 4 < 10*g 3) →
      (¬ ∃ a phase error : ℝ, 8 ≤ a ∧ 0 ≤ error ∧
        ∀ i, i ≠ 0 → ∃ n j : ℤ, |g i-a*n| ≤ error ∧
          8*(j:ℝ)+1+error*(1+8/a) ≤ (n:ℝ)*phase ∧
          (n:ℝ)*phase ≤ 8*(j:ℝ)+7-error*(1+8/a)) →
      Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 51 < g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  apply bandClearPoint_above51_of_large_slow _ pin ordered fast
  intro f pinF orderedF fastF slowF
  by_cases cap51 : f 5 ≤ 51 ∧ 128 ≤ f 6
  · exact bandClearPoint_of_slow_cap51 pinF orderedF cap51.1 cap51.2
  by_cases pair : f 4 ≤ 17 ∧ 40 ≤ f 5
  · exact bandClearPoint_of_twoFast pinF orderedF pair.1 pair.2
  by_cases triple : f 3 ≤ 17 ∧ 8 / f 5 + 2 / f 4 ≤ (1/6 : ℝ)
  · have ha : 0 < f 4 := by
      have h := orderedF (show (0 : Fin 7) ≤ 4 by decide)
      linarith
    exact bandClearPoint_of_threeFast pinF orderedF triple.1 ha triple.2
  by_cases near : ∀ j, j ≠ 6 → |f j - narrowCore j| ≤ 1/1000
  · exact bandClearPoint_of_narrowCore near fastF.le
  let k : ℤ := ⌈(f 6-7)/8⌉
  let start := (8*(k:ℝ)+1)/f 1
  by_cases lap : start ≤ 7 ∧ f 6*start ≤ 8*(k:ℝ)+7
  · exact bandClearPoint_of_fast_commonLap pinF orderedF lap
  by_cases split : 6 ≤ f 1 ∧ f 3-f 1 ≤ 2 ∧ 10*f 3 ≤ f 4
  · exact bandClearPoint_of_separated_triples pinF orderedF split.1 split.2.1 split.2.2
  have splitFail : f 1 < 6 ∨ 2 < f 3-f 1 ∨ f 4 < 10*f 3 := by
    rcases not_and_or.mp split with low | rest
    · exact Or.inl (lt_of_not_ge low)
    · exact Or.inr ((not_and_or.mp rest).imp lt_of_not_ge lt_of_not_ge)
  by_cases harmonic : ∃ a phase error : ℝ, 8 ≤ a ∧ 0 ≤ error ∧
      ∀ i, i ≠ 0 → ∃ n j : ℤ, |f i-a*n| ≤ error ∧
        8*(j:ℝ)+1+error*(1+8/a) ≤ (n:ℝ)*phase ∧
        (n:ℝ)*phase ≤ 8*(j:ℝ)+7-error*(1+8/a)
  · obtain ⟨a,phase,error,ha,he,h⟩ := harmonic
    exact bandClearPoint_of_harmonic_phase pinF ha he h
  push Not at near
  exact residual f pinF orderedF fastF slowF
    (fun cap => lt_of_not_ge fun hf => cap51 ⟨cap, hf⟩)
    (fun cap => lt_of_not_ge fun hf => pair ⟨cap, hf⟩)
    (fun cap => lt_of_not_ge fun hw => triple ⟨cap, hw⟩) near (not_and_or.mp lap |>.imp lt_of_not_ge lt_of_not_ge) splitFail harmonic

#print axioms bandClearPoint_of_twoFast_cell
#print axioms bandClearPoint_of_twoFast
#print axioms bandClearPoint_of_twoFast_or_large_core
#print axioms bandClearPoint_of_threeFast
#print axioms bandClearPoint_of_threeFast_ge60
#print axioms bandClearPoint_above51_of_retained_residual

end Fresh.TailStrip49
