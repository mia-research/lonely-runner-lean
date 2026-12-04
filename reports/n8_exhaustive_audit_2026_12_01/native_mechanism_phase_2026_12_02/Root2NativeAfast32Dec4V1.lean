import Parent2529CascadeV3
import Parent2529CascadeChainsV1
import Parent2529PhasesV1

/-! Rules: 1, 7, 8, 13, 16, 18, 20, 22.
Report-only actual-prefix branch for saved parent id 2. Root owns compilation.
No new vector/population/cascade run. This file does not assert a whole-parent
result or residual-cell coverage.
-/
namespace N8Review.Root2NativeAfast32Dec4V1

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529CascadeChains
open N8Review.Parent2529Phases

def Root2Domain (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧
  2 ≤ g 2 ∧ g 2 ≤ 3 ∧
  4 ≤ g 3 ∧ g 3 ≤ 5 ∧
  6 ≤ g 4 ∧ g 4 ≤ 7 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧
  25 ≤ g 6 ∧ g 6 ≤ 26 ∧
  g 1 ≤ g 2

theorem root2_start_clear_except {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (i : Fin 7) (hne : i ≠ 5) :
    (1/8 : ℝ) ≤ distInt (g i*(1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · exact (hne rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 6*(1/8))
    apply clear_of_window 3 <;> norm_num <;> linarith

theorem root2_start_move_to_E {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hgt : 7 < g 5) : IsMove (readings g) (1/8) (9/g 5/8) := by
  have hphase : |g 5*(1/8)-(1:ℤ)| < 1/8 := by
    rw [abs_lt]
    norm_num
    rcases hp with ⟨_,_,_,_,_,_,_,_,_,h5l,h5u,_,_,_⟩
    constructor <;> linarith
  have hblocked : InWay (g 5) (1/8) := by
    apply inWay_of_scaled_zone (z := 1)
    · norm_num
      linarith
    · norm_num
      rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,h5u,_,_,_⟩
      linarith
  have hopen : nextOpening (g 5) (1/8) = 9/g 5/8 := by
    rw [nextOpening_eq hphase]
    field_simp <;> ring
  apply parent_move_of_unique_blocker (R := 1) (T := 9/g 5) 5 hblocked ?_ hopen
  intro d hd hw
  obtain ⟨i,hi⟩ := reading_index_of_mem hd
  by_cases he : i=5
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (root2_start_clear_except hp i he)) hw).elim

theorem root2_start_step_to_E {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hgt : 7 < g 5) : step (readings g) (1/8) = 9/g 5/8 :=
  parent_step_eq_of_move (R := 1) (T := 9/g 5) (root2_start_move_to_E hp hgt)

theorem root2_start_step_fixed {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (heq : g 5=7) : step (readings g) (1/8) = 1/8 := by
  apply parent_step_eq_of_clear (R := 1)
  intro i
  apply not_lt_of_ge
  by_cases hi : i=5
  · subst i
    apply clear_of_window 0 <;> rw [heq] <;> norm_num
  · exact root2_start_clear_except hp i hi

/-- If the actual step from E is to A and the x6 phase at A is the open
31-to-33 band, then x6 was on the closed-clear side at E: `9*g6≤31*g5`.
This implication uses the actual max-opening premise, not a guessed phase.
-/
theorem e_to_A_actual_forces_Efast_below31 {g : Fin 7 → ℝ}
    (hp : Root2Domain g) (hgt : 7 < g 5)
    (hEA : step (readings g) (9/g 5/8) = 9/g 4/8)
    (hAfast : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) :
    9*g 6 ≤ 31*g 5 := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,h4u,_,_,h6l,h6u,_⟩
  have h45 : g 4 < g 5 := by linarith
  have hg5 : (0:ℝ)<g 5 := by linarith
  have hg6 : (0:ℝ)<g 6 := by linarith
  have hg4 : (0:ℝ)<g 4 := by linarith
  have hEupper : 9*g 6 < 33*g 5 := by nlinarith [hAfast.2,h45]
  have hAphase := ratio_phase (d := g 6) (C := 9) (q := g 4)
    hg4 4 (by norm_num; exact hAfast.1) (by norm_num; exact hAfast.2)
  have hA_lt : 9/g 4/8 < nextOpening (g 6) (9/g 4/8) :=
    lt_nextOpening hg6 hAphase.1
  rw [hAphase.2] at hA_lt
  by_contra hbelow
  have hElower : 31*g 5 < 9*g 6 := lt_of_not_ge hbelow
  have hEphase := ratio_phase (d := g 6) (C := 9) (q := g 5)
    hg5 4 (by norm_num; exact hElower) (by norm_num; exact hEupper)
  have hmE : IsMove (readings g) (9/g 5/8) (9/g 4/8) := by
    have hm := isMove_step (readings g) (9/g 5/8)
    rw [hEA] at hm
    exact hm
  rcases hmE with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
  · exact (not_lt_of_ge (by
      change (1/8:ℝ) ≤ distInt (g 6*(9/g 5/8))
      apply ratio_clear hg5 4 <;> norm_num <;> linarith) hEphase.1).elim
  · have hmaxF : 33/g 6/8 ≤ 9/g 4/8 := by
      have hx := hmax (g 6) (reading_mem g 6) hEphase.1
      rw [hEphase.2] at hx
      exact hx
    exact (not_lt_of_ge hmaxF hA_lt).elim

#print axioms root2_start_clear_except
#print axioms root2_start_move_to_E
#print axioms root2_start_step_to_E
#print axioms root2_start_step_fixed
#print axioms e_to_A_actual_forces_Efast_below31
end N8Review.Root2NativeAfast32Dec4V1
