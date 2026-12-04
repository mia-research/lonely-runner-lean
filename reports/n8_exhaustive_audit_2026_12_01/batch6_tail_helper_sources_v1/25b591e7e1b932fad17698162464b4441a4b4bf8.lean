import Fresh.TailPrefixWidth
import Fresh.TailPrefix112Replay
import Fresh.TailTwoFast
import Fresh.TailFivePrefix96Replay
import Fresh.TailFourPrefix47Replay

namespace Fresh.TailStrip49

open Set Fresh.CascadeBlockGaps

/-- The two rates fit whenever the retained cell has room for the
first wait and at most two waits of the faster reading. -/
theorem bandClearPoint_of_twoFast_delay {g : Fin 7 → ℝ} {L U : ℝ}
    (ordered : Monotone g) (ha : 0 < g 5)
    (window : InBandCell L U) (fits : 2/g 5 + 4/g 6 ≤ U-L)
    (slow : ∀ j : Fin 7, j.val < 5 → ∀ R ∈ Icc L U,
      (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    Fresh.BandNoCarve.BandClearPoint g := by
  have hb := ha.trans_le (ordered (by decide : (5 : Fin 7) ≤ 6))
  have short : 1 / (4 * g 6) ≤ 3 / (4 * g 5) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < 4 * g 5)
      (mul_le_mul_of_nonneg_left (ordered (by decide : (5 : Fin 7) ≤ 6)) (by norm_num : (0:ℝ) ≤ 4))
    apply h.trans
    rw [show 3 / (4 * g 5) = 3 * (1 / (4 * g 5)) by ring]
    have hp : 0 ≤ 1 / (4 * g 5) := by positivity
    linarith
  obtain ⟨t,htL,htU,clear⟩ := insert_gap ha short (single_gap hb) (L/8)
  have hscale : 8 * (2 * (1/(4*g 6)) + 1/(4*g 5)) = 4/g 6 + 2/g 5 := by ring
  have htL' : L ≤ 8*t := by linarith
  have htU' : 8*t ≤ U := by linarith
  refine ⟨8*t, window.1.trans htL', htU'.trans window.2.2.1,
    window.2.2.2.imp (htU'.trans ·) (·.trans htL'), fun j => ?_⟩
  have htime : 8*t/8 = t := by ring
  by_cases hj : j.val < 5
  · exact slow j hj (8*t) ⟨htL',htU'⟩
  have htop : j = 5 ∨ j = 6 := by
    have hval : j.val = 5 ∨ j.val = 6 := by omega
    simpa only [Fin.ext_iff] using hval
  rcases htop with rfl | rfl <;> rw [htime] <;> exact clear _ (by simp)

end Fresh.TailStrip49

namespace Fresh.FiniteRelations

/-- Every six-reading prefix capped at 112 has a strict witness in one
of the two pinned windows. -/
theorem strictSixPrefix112 : StrictSixPrefix 112 :=
  strictSixPrefix_of_checked (by decide) Fresh.TailStrip49.prefix112Checked

/-- The same width certificate absorbs an arbitrary last reading of at
least 2048 over the entire cap-112 slow domain. -/
theorem bandClearPoint_of_slow_cap112 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (slow : g 5 ≤ 112) (fast : 2048 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L,U,hW,width,hslow⟩ := retainedCell_of_prefix_check (by decide)
    Fresh.TailStrip49.prefix112Checked pin ordered slow
  exact Fresh.TailStrip49.clear_of_retained_width (den := 1024)
    (by decide) hW width hslow (by norm_num; exact fast)

/-- Above 2048, a failure in both windows must have its sixth reading above 112. -/
theorem slow_above112_of_failure {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (fast : 2048 ≤ g 6)
    (failure : ¬ Fresh.BandNoCarve.BandClearPoint g) : 112 < g 5 :=
  lt_of_not_ge fun slow => failure (bandClearPoint_of_slow_cap112 pin ordered slow fast)

/-- Above 2048 the cap-112 one-fast certificate and the cap-96
two-fast certificate leave only prefixes above both bounds. -/
theorem large_prefix_of_failure_above2048 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (fast : 2048 ≤ g 6)
    (failure : ¬ Fresh.BandNoCarve.BandClearPoint g) :
    96 < g 4 ∧ 112 < g 5 := by
  have slow := slow_above112_of_failure pin ordered fast failure
  refine ⟨lt_of_not_ge (fun cap => failure ?_), slow⟩
  obtain ⟨L,U,window,width,retained⟩ := retainedCell_of_fivePrefix_check
    (by decide) Fresh.TailStrip49.fivePrefix96Checked pin ordered cap
  apply Fresh.TailStrip49.bandClearPoint_of_twoFast_delay ordered
    (by linarith : 0 < g 5) window _ retained
  have hw : (1/50 : ℝ) ≤ U-L := by simpa using width
  have h₅ : 2 / g 5 ≤ (2 / 112 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 5)).mpr (by nlinarith only [slow])
  have h₆ : 4 / g 6 ≤ (4 / 2048 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 6)).mpr (by nlinarith only [fast])
  norm_num at hw ⊢
  linarith

/-- Apply the three-fast delay after the one- and two-fast exclusions.
A fourth reading capped at 47 also leaves no unbounded last reading. -/
theorem four_slow_above47_of_failure {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (fast : 2048 ≤ g 6)
    (failure : ¬ Fresh.BandNoCarve.BandClearPoint g) : 47 < g 3 := by
  obtain ⟨h₄, h₅⟩ := large_prefix_of_failure_above2048 pin ordered fast failure
  refine lt_of_not_ge (fun cap => failure ?_)
  obtain ⟨L,U,window,width,slow⟩ := Fresh.TailStrip49.retained_four_slow
    Fresh.TailStrip49.fourPrefix47Checked (by decide) pin ordered (cap.trans (by norm_num)) cap
  apply Fresh.TailStrip49.bandClearPoint_of_threeFast_weighted ordered
    (by linarith : 0 < g 4) window _ slow
  have w : (1/16 : ℝ) ≤ U-L := by simpa using width
  have d₄ : 2/g 4 ≤ (2/96 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 4)).mpr (by nlinarith only [h₄])
  have d₅ : 4/g 5 ≤ (4/112 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 5)).mpr (by nlinarith only [h₅])
  have d₆ : 8/g 6 ≤ (8/2048 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 6)).mpr (by nlinarith only [fast])
  norm_num at w ⊢
  linarith

#print axioms four_slow_above47_of_failure
#print axioms large_prefix_of_failure_above2048

#print axioms strictSixPrefix112
#print axioms slow_above112_of_failure

end Fresh.FiniteRelations
