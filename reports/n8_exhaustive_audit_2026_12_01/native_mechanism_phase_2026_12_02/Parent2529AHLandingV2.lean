import Parent2529PhasesV1
import Parent2529TerminalV1

namespace N8Review.Parent2529AHLanding
open Fresh Fresh.Cascade N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529Terminal

theorem x4_landing_clear_except_top {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4) (i : Fin 7) (hne : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 4/8))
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
  · exact (hne rfl).elim

theorem top_phase_at_x4_landing {g : Fin 7 → ℝ} (hp : Parent g)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    InWay (g 6) (9/g 4/8) ∧
      nextOpening (g 6) (9/g 4/8) = 41/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 5 (by norm_num; exact hlo) (by norm_num; exact hhi)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 4/8) = (((5:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 41/g 6/8 := by ring

theorem x4_landing_top_move {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    IsMove (readings g) (9/g 4/8) (41/g 6/8) := by
  have ht := top_phase_at_x4_landing hp hlo hhi
  apply parent_move_of_unique_blocker (R := 9/g 4) (T := 41/g 6) 6 ht.1 ?_ ht.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hik : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (x4_landing_clear_except_top hp h36 i hik)) hw).elim

theorem x4_landing_step_and_terminal {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    step (readings g) (9/g 4/8) = 41/g 6/8 ∧
      step (readings g) (41/g 6/8) = 41/g 6/8 :=
  ⟨parent_step_eq_of_move (R := 9/g 4) (T := 41/g 6)
    (x4_landing_top_move hp h36 hlo hhi), terminal_step_fixed hp hhi.le⟩

theorem x4_landing_step_fixed {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hn : ¬(39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4)) :
    step (readings g) (9/g 4/8) = 9/g 4/8 := by
  have hTop : (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8)) := by
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
    have hpos : (0:ℝ)<g 4 := by linarith
    by_cases hle : 9*g 6 ≤ 39*g 4
    · apply ratio_clear hpos 4 <;> norm_num <;> linarith
    · have hhi : 41*g 4 ≤ 9*g 6 := by
        by_contra hh
        apply hn
        constructor <;> linarith
      apply ratio_clear hpos 5 <;> norm_num <;> linarith
  apply parent_step_eq_of_clear (R := 9/g 4)
  intro i
  apply not_lt_of_ge
  by_cases hi : i = 6
  · subst i; exact hTop
  · exact x4_landing_clear_except_top hp h36 i hi

#print axioms x4_landing_clear_except_top
#print axioms top_phase_at_x4_landing
#print axioms x4_landing_top_move
#print axioms x4_landing_step_and_terminal
#print axioms x4_landing_step_fixed
end N8Review.Parent2529AHLanding

