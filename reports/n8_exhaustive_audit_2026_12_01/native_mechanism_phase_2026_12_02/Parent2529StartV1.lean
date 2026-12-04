import Parent2529CascadeV3

namespace N8Review.Parent2529Start
open Fresh Fresh.Cascade Fresh.Localisation N8Review.Parent2529CascadeV3

theorem start_clear_except {g : Fin 7 → ℝ} (hp : Parent g)
    (i : Fin 7) (hne : i ≠ 5) :
    (1/8 : ℝ) ≤ distInt (g i * (1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  fin_cases i
  · change (1/8 : ℝ) ≤ distInt (g 0 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 1 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 2 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 3 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 4 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · exact (hne rfl).elim
  · change (1/8 : ℝ) ≤ distInt (g 6 * (1/8))
    apply clear_of_window 3 <;> norm_num <;> linarith

theorem start_move_to_E {g : Fin 7 → ℝ} (hp : Parent g)
    (hgt : 7 < g 5) :
    IsMove (readings g) (1/8) (9/g 5/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hphase : |g 5 * (1/8) - (1 : ℤ)| < 1/8 := by
    rw [abs_lt]
    norm_num
    constructor <;> linarith
  have hblocked : InWay (g 5) (1/8) := by
    apply inWay_of_scaled_zone (z := 1)
    · norm_num; linarith
    · norm_num; linarith
  have hopen : nextOpening (g 5) (1/8) = 9/g 5/8 := by
    rw [nextOpening_eq hphase]
    field_simp <;> ring
  apply parent_move_of_unique_blocker (R := 1) (T := 9/g 5) 5 hblocked ?_ hopen
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases he : i = 5
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (start_clear_except hp i he)) hw).elim

theorem start_step_to_E {g : Fin 7 → ℝ} (hp : Parent g)
    (hgt : 7 < g 5) :
    step (readings g) (1/8) = 9/g 5/8 :=
  parent_step_eq_of_move (R := 1) (T := 9/g 5) (start_move_to_E hp hgt)

theorem start_step_fixed {g : Fin 7 → ℝ} (hp : Parent g)
    (heq : g 5 = 7) :
    step (readings g) (1/8) = 1/8 := by
  apply parent_step_eq_of_clear (R := 1)
  intro i
  apply not_lt_of_ge
  by_cases hi : i = 5
  · subst i
    apply clear_of_window 0 <;> rw [heq] <;> norm_num
  · exact start_clear_except hp i hi

#print axioms start_clear_except
#print axioms start_move_to_E
#print axioms start_step_to_E
#print axioms start_step_fixed
end N8Review.Parent2529Start

