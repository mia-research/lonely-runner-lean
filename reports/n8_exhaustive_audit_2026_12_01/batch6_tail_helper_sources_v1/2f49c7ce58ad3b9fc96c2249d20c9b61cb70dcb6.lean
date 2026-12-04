import Fresh.TailTwoFast
import Fresh.TailStructuralReduction

namespace Fresh.TailStrip49

open Set Fresh.CascadeBlockGaps

set_option maxHeartbeats 0 in
theorem twoFastCap26WidthCheck :
    (List.range' 1 26).all (fun a => checkFirstAtDepth (paddedCappedWidthCover 26 1 14) a 48) = true := by
  native_decide

private theorem bandClearPoint_of_twoFast_width_check {cap den depth : ℕ}
    (checked : (List.range' 1 26).all (fun a =>
      checkFirstAtDepth (paddedCappedWidthCover cap 1 den) a depth) = true)
    (hden : 0 < den) {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hcap : g 4 ≤ cap)
    (hmax : g 4 ≤ 51) (ha : 0 < g 5) (hb : 0 < g 6)
    (fits : 2/g 5 + 4/g 6 ≤ 1/(den:ℝ)) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L,U,window,width,slow⟩ :=
    retainedCell_of_twoFast_capped_check checked hden pin ordered hmax hcap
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

/-- A fifth reading capped at 26 suffices for the effective cutoff 128. -/
theorem bandClearPoint_of_twoFast_cap26 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 4 ≤ 26)
    (h₅ : 51 ≤ g 5) (h₆ : 128 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  have ha : 0 < g 5 := by linarith
  have hb : 0 < g 6 := by linarith
  apply bandClearPoint_of_twoFast_width_check twoFastCap26WidthCheck (by decide)
    pin ordered cap (by linarith) ha hb
  have h₅' : 2 / g 5 ≤ (2/51 : ℝ) :=
    (div_le_iff₀ ha).mpr (by nlinarith only [h₅])
  have h₆' : 4 / g 6 ≤ (4/128 : ℝ) :=
    (div_le_iff₀ hb).mpr (by nlinarith only [h₆])
  norm_num
  linarith

set_option maxHeartbeats 0 in
theorem twoFastCap47WidthCheck :
    (List.range' 1 26).all (fun a => checkFirstAtDepth (paddedCappedWidthCover 47 1 25) a 64) = true := by
  native_decide

/-- For the wider prefix, the two leading rates enter only through the
joint delay they need inside the retained cell. -/
theorem bandClearPoint_of_twoFast_cap47 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 4 ≤ 47)
    (fits : 2/g 5 + 4/g 6 ≤ 1/25) : Fresh.BandNoCarve.BandClearPoint g := by
  have h₅ := ordered (by decide : (0 : Fin 7) ≤ 5)
  have h₆ := ordered (by decide : (0 : Fin 7) ≤ 6)
  rw [pin] at h₅ h₆
  exact bandClearPoint_of_twoFast_width_check twoFastCap47WidthCheck (by decide)
    pin ordered cap (by linarith) (by linarith) (by linarith) fits

/-- A wider prefix domain gives a second explicit tail cutoff. -/
theorem large_prefix_of_failure_above5100 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (fast : 5100 ≤ g 6)
    (failure : ¬ Fresh.BandNoCarve.BandClearPoint g) :
    47 < g 4 ∧ 51 < g 5 := by
  have h₅ : 51 < g 5 := by
    by_contra! h
    exact failure (bandClearPoint_of_slow_cap51 pin ordered h (by linarith))
  refine ⟨?_,h₅⟩
  by_contra! cap
  apply failure
  have ha : 0 < g 5 := by linarith
  have hb : 0 < g 6 := by linarith
  apply bandClearPoint_of_twoFast_cap47 pin ordered cap
  have h₅' : 2 / g 5 ≤ (2/51 : ℝ) :=
    (div_le_iff₀ ha).mpr (by nlinarith only [h₅])
  have h₆' : 4 / g 6 ≤ (4/5100 : ℝ) :=
    (div_le_iff₀ hb).mpr (by nlinarith only [fast])
  norm_num
  linarith

#print axioms large_prefix_of_failure_above5100

/-- At or above 128, either the sixth reading is capped at 51 or the last
two readings fit the retained cell certified through a fifth reading of 26. -/
theorem large_prefix_of_failure {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (fast : 128 ≤ g 6)
    (failure : ¬ Fresh.BandNoCarve.BandClearPoint g) :
    26 < g 4 ∧ 51 < g 5 := by
  have h₅ : 51 < g 5 := by
    by_contra! hcap
    exact failure (bandClearPoint_of_slow_cap51 pin ordered hcap fast)
  refine ⟨?_,h₅⟩
  by_contra! hcap
  exact failure (bandClearPoint_of_twoFast_cap26 pin ordered hcap h₅.le fast)

#print axioms bandClearPoint_of_twoFast_cap26
#print axioms large_prefix_of_failure

end Fresh.TailStrip49

namespace Fresh.FiniteRelations

/-- The cap of 26 on the fifth reading suffices to finish both append
steps. The line and plane alternatives pass through unchanged. -/
theorem complete_tail_dispatch_cap26
    {line : (Fin 5 → ℝ) → Prop} {six : (Fin 6 → ℝ) → Prop}
    (dispatch : TailDispatch line six 26 0) :
    TailDispatch line six 128 2 := by
  intro a b c v ha hab hbc hv ordered
  rcases dispatch a b c v ha hab hbc hv ordered with clear | lineType | planeType | capped
  · exact Or.inl clear
  · exact Or.inr (Or.inl lineType)
  · exact Or.inr (Or.inr (Or.inl planeType))
  by_cases fast : 128 ≤ v 2
  · let g : Fin 7 → ℝ := ![1,a,b,c,v 0,v 1,v 2]
    have hg : Monotone g := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact ha
      · exact hab
      · exact hbc
      · exact hv 0
      · exact ordered (by decide : (0 : Fin 3) ≤ 1)
      · exact ordered (by decide : (1 : Fin 3) ≤ 2)
    have clear : Fresh.BandNoCarve.BandClearPoint g := by
      by_contra failure
      exact (not_lt_of_ge capped)
        (Fresh.TailStrip49.large_prefix_of_failure (g := g) rfl hg fast failure).1
    obtain ⟨R,h₁,h₁₅,hW,clear⟩ := clear
    have hpin : (1/8:ℝ) ≤ distInt (R/8) := by simpa [g] using clear 0
    refine Or.inl ⟨R/8,?_,hpin,clear 1,clear 2,clear 3,fun i => ?_⟩
    · rcases hW with h | h
      · exact Or.inl ⟨by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
    · fin_cases i
      · exact clear 4
      · exact clear 5
      · exact clear 6
  · exact Or.inr (Or.inr (Or.inr (le_of_not_ge fast)))

#print axioms complete_tail_dispatch_cap26

end Fresh.FiniteRelations
