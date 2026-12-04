import Parent2529CascadeV3
import Parent2529PhasesV1

/-! Rules: 1, 7, 8, 13, 16, 18, 20, 22.
Report-only first phase module for the exact closed saved parent 2. The seed
A=9/g4 is a named native opening, not claimed to be visited by the cascade
from 1/8. Root owns compilation. -/
namespace N8Review.Root2NativeSeedRouteDec4V2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases

def Root2Domain (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧ 2 ≤ g 2 ∧ g 2 ≤ 3 ∧
  4 ≤ g 3 ∧ g 3 ≤ 5 ∧ 6 ≤ g 4 ∧ g 4 ≤ 7 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧ 25 ≤ g 6 ∧ g 6 ≤ 26 ∧ g 1 ≤ g 2

/-- Fast x6 is in its 31-to-33 band at the named A opening. -/
theorem A_fast_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) :
    InWay (g 6) (9/g 4/8) ∧ nextOpening (g 6) (9/g 4/8) = 33/g 6/8 := by
  rcases hp with ⟨_,_,_,_,_,_,_,h4l,_,_,_,h6l,_,_⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 4 (by norm_num; exact hfast.1)
      (by norm_num; exact hfast.2)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 6) (9/g 4/8) = (((4:ℤ):ℝ)+1/8)/g 6 := h.2
    _ = 33/g 6/8 := by ring

/-- At A, fast x6 in its open band forces the neighboring x3 reader clear;
their bad phase intervals are disjoint on the whole parent. -/
theorem A_fast_forces_x3_clear {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) :
    9*g 3 ≤ 7*g 4 := by
  rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,_,h6l,_,_⟩
  nlinarith [hfast.2]

/-- If x3 is active at A, the x6 31-to-33 active phase is impossible. -/
theorem A_x3_activity_forces_fast_clear {g : Fin 7 → ℝ}
    (hp : Root2Domain g) (hx3 : 7*g 4 < 9*g 3) :
    ¬(31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) := by
  rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,_,h6l,_,_⟩
  rintro ⟨_,hfasthi⟩
  nlinarith

/-- All readers except x6 are clear at A when x6 has the 31-to-33 phase. -/
theorem A_fast_clear_except_x6 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4)
    (i : Fin 7) (hi : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 4/8)) := by
  have h3clear := A_fast_forces_x3_clear hp hfast
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  have h4hi : 75 < 11*g 4 := by nlinarith [hfast.2,h6l]
  have h45 : g 4 ≤ g 5 := by linarith
  have h5hi : 3*g 5 ≤ 5*g 4 := by nlinarith [h4hi,h5u]
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 4/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi rfl).elim

/-- At F4=33/g6 the complete Root2 reading set is clear, including the
closed endpoints. -/
theorem F4_clear_all {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4)
    (i : Fin 7) : (1/8:ℝ) ≤ distInt (g i*(33/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  have h45 : g 4 ≤ g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(33/g 6/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(33/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hfast.2]
  · change (1/8:ℝ) ≤ distInt (g 5*(33/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [h45,hfast.2]
  · change (1/8:ℝ) ≤ distInt (g 6*(33/g 6/8))
    apply ratio_clear hpos 4 <;> norm_num <;> linarith

/-- The A-fast branch is an actual native move to F4 followed by a fixed
step. This remains a seed-A result, not a claim that the start visits A. -/
theorem A_fast_move_and_fixed {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) :
    step (readings g) (9/g 4/8) = 33/g 6/8 ∧
    step (readings g) (33/g 6/8) = 33/g 6/8 := by
  have h6pos : (0:ℝ)<g 6 := by rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,_,_⟩; linarith
  have hphase := A_fast_phase hp hfast
  have hmove : IsMove (readings g) (9/g 4/8) (33/g 6/8) := by
    apply parent_move_of_unique_blocker (R := 9/g 4) (T := 33/g 6) 6 hphase.1 ?_
      (by simpa using hphase.2)
    intro d hd hw
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    by_cases hx : i=6
    · subst i; exact hi.symm
    · rw [← hi] at hw
      exact ((not_lt_of_ge (A_fast_clear_except_x6 hp hfast i hx)) hw).elim
  have hstep : step (readings g) (9/g 4/8) = 33/g 6/8 :=
    parent_step_eq_of_move hmove
  have hfix : step (readings g) (33/g 6/8) = 33/g 6/8 := by
    apply parent_step_eq_of_clear (R := 33/g 6)
    intro i
    apply not_lt_of_ge (F4_clear_all hp hfast i)
  exact ⟨hstep,hfix⟩

#print axioms A_fast_phase
#print axioms A_fast_forces_x3_clear
#print axioms A_x3_activity_forces_fast_clear
#print axioms A_fast_clear_except_x6
#print axioms F4_clear_all
#print axioms A_fast_move_and_fixed
end N8Review.Root2NativeSeedRouteDec4V2
