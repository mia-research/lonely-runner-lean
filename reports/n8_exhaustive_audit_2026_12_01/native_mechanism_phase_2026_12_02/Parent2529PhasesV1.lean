import Parent2529CascadeV3

namespace N8Review.Parent2529Phases
open Fresh Fresh.Cascade Fresh.Localisation N8Review.Parent2529CascadeV3

theorem ratio_clear {d C q : ℝ} (hq : 0 < q) (z : ℤ)
    (hl : (8*(z:ℝ)+1)*q ≤ C*d)
    (hu : C*d ≤ (8*(z:ℝ)+7)*q) :
    (1/8 : ℝ) ≤ distInt (d*(C/q/8)) := by
  have he : d*(C/q/8) = C*d/(8*q) := by field_simp
  rw [he]
  apply clear_of_window z
  · rw [le_div_iff₀ (by positivity : (0:ℝ)<8*q)]
    nlinarith only [hl]
  · rw [div_le_iff₀ (by positivity : (0:ℝ)<8*q)]
    nlinarith only [hu]

theorem ratio_phase {d C q : ℝ} (hq : 0 < q) (z : ℤ)
    (hl : (8*(z:ℝ)-1)*q < C*d)
    (hu : C*d < (8*(z:ℝ)+1)*q) :
    InWay d (C/q/8) ∧
      nextOpening d (C/q/8) = ((z:ℝ)+1/8)/d := by
  have he : d*(C/q/8) = C*d/(8*q) := by field_simp
  have hlow : (z:ℝ)-1/8 < C*d/(8*q) := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<8*q)]
    nlinarith only [hl]
  have hhigh : C*d/(8*q) < (z:ℝ)+1/8 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*q)]
    nlinarith only [hu]
  have hab : |d*(C/q/8)-(z:ℝ)| < 1/8 := by
    rw [he, abs_lt]
    constructor <;> linarith
  refine ⟨?_, nextOpening_eq hab⟩
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ z) hab

theorem E_clear_except {g : Fin 7 → ℝ} (hp : Parent g)
    (i : Fin 7) (hi4 : i ≠ 4) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

theorem E_x4_clear {g : Fin 7 → ℝ} (hp : Parent g)
    (hc : 9*g 4 ≤ 7*g 5) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 5) 0 <;> norm_num <;> linarith

theorem E_top_clear {g : Fin 7 → ℝ} (hp : Parent g)
    (hc : ¬(31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5)) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  by_cases hle : 9*g 6 ≤ 31*g 5
  · apply ratio_clear hpos 3 <;> norm_num <;> linarith
  · have hhi : 33*g 5 ≤ 9*g 6 := by
      by_contra hh
      apply hc
      constructor <;> linarith
    apply ratio_clear hpos 4 <;> norm_num <;> linarith

theorem F_clear_except {g : Fin 7 → ℝ} (hp : Parent g)
    (hentry : 9*g 6 < 33*g 5)
    (i : Fin 7) (hi4 : i ≠ 4) :
    (1/8:ℝ) ≤ distInt (g i*(33/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(33/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(33/g 6/8))
    apply ratio_clear hpos 4 <;> norm_num <;> linarith

theorem F_x4_clear {g : Fin 7 → ℝ} (hp : Parent g)
    (hc : 33*g 4 ≤ 7*g 6) :
    (1/8:ℝ) ≤ distInt (g 4*(33/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 6) 0 <;> norm_num <;> linarith

#print axioms ratio_clear
#print axioms ratio_phase
#print axioms E_clear_except
#print axioms E_x4_clear
#print axioms E_top_clear
#print axioms F_clear_except
#print axioms F_x4_clear
end N8Review.Parent2529Phases

