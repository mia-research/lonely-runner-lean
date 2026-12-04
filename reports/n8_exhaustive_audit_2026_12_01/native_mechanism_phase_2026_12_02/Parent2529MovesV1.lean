import Parent2529PhasesV1

namespace N8Review.Parent2529Moves
open Fresh Fresh.Cascade N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases

theorem E_x4_phase {g : Fin 7 → ℝ} (hp : Parent g)
    (hz : 7*g 5 < 9*g 4) :
    InWay (g 4) (9/g 5/8) ∧ nextOpening (g 4) (9/g 5/8) = 9/g 4/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h := ratio_phase (d := g 4) (C := 9) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 4) (9/g 5/8) = (((1:ℤ):ℝ)+1/8)/g 4 := h.2
       _ = 9/g 4/8 := by ring

theorem E_top_phase {g : Fin 7 → ℝ} (hp : Parent g)
    (hz : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5) :
    InWay (g 6) (9/g 5/8) ∧ nextOpening (g 6) (9/g 5/8) = 33/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 4 (by norm_num; exact hz.1) (by norm_num; exact hz.2)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 5/8) = (((4:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 33/g 6/8 := by ring

theorem E_top_zone_of_way {g : Fin 7 → ℝ} (hp : Parent g)
    (hw : InWay (g 6) (9/g 5/8)) :
    31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 := by
  by_contra hn
  exact (not_lt_of_ge (E_top_clear hp hn)) hw

theorem E_move_to_A {g : Fin 7 → ℝ} (hp : Parent g)
    (hz : 7*g 5 < 9*g 4) :
    IsMove (readings g) (9/g 5/8) (9/g 4/8) := by
  have h4 := E_x4_phase hp hz
  apply parent_move_of_latest_candidate (R := 9/g 5) (T := 9/g 4) 4 h4.1 ?_ h4.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi4 : i = 4
  · subst i; rw [h4.2]
  · by_cases hi6 : i = 6
    · subst i
      rw [(E_top_phase hp (E_top_zone_of_way hp hw)).2]
      have hb := hp
      rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
      have hcomp : 33/g 6 ≤ 9/g 4 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 4)]
        have hdom := x4_opening_dominates_top hp
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · exact ((not_lt_of_ge (E_clear_except hp i hi4 hi6)) hw).elim

theorem E_move_to_F {g : Fin 7 → ℝ} (hp : Parent g)
    (hc : 9*g 4 ≤ 7*g 5)
    (hz : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5) :
    IsMove (readings g) (9/g 5/8) (33/g 6/8) := by
  have ht := E_top_phase hp hz
  apply parent_move_of_unique_blocker (R := 9/g 5) (T := 33/g 6) 6 ht.1 ?_ ht.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi4 : i = 4
    · subst i; exact ((not_lt_of_ge (E_x4_clear hp hc)) hw).elim
    · exact ((not_lt_of_ge (E_clear_except hp i hi4 hi6)) hw).elim

theorem E_step_fixed {g : Fin 7 → ℝ} (hp : Parent g)
    (hc : 9*g 4 ≤ 7*g 5)
    (hn : ¬(31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5)) :
    step (readings g) (9/g 5/8) = 9/g 5/8 := by
  apply parent_step_eq_of_clear (R := 9/g 5)
  intro i
  apply not_lt_of_ge
  by_cases hi4 : i = 4
  · subst i; exact E_x4_clear hp hc
  · by_cases hi6 : i = 6
    · subst i; exact E_top_clear hp hn
    · exact E_clear_except hp i hi4 hi6

theorem F_x4_phase {g : Fin 7 → ℝ} (hp : Parent g)
    (hz : 7*g 6 < 33*g 4) :
    InWay (g 4) (33/g 6/8) ∧ nextOpening (g 4) (33/g 6/8) = 9/g 4/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h := ratio_phase (d := g 4) (C := 33) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 1 (by norm_num; exact hz) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 4) (33/g 6/8) = (((1:ℤ):ℝ)+1/8)/g 4 := h.2
       _ = 9/g 4/8 := by ring

theorem F_move_to_A {g : Fin 7 → ℝ} (hp : Parent g)
    (hentry : 9*g 6 < 33*g 5) (hz : 7*g 6 < 33*g 4) :
    IsMove (readings g) (33/g 6/8) (9/g 4/8) := by
  have h4 := F_x4_phase hp hz
  apply parent_move_of_unique_blocker (R := 33/g 6) (T := 9/g 4) 4 h4.1 ?_ h4.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi4 : i = 4
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (F_clear_except hp hentry i hi4)) hw).elim

theorem F_step_fixed {g : Fin 7 → ℝ} (hp : Parent g)
    (hentry : 9*g 6 < 33*g 5) (hc : 33*g 4 ≤ 7*g 6) :
    step (readings g) (33/g 6/8) = 33/g 6/8 := by
  apply parent_step_eq_of_clear (R := 33/g 6)
  intro i
  apply not_lt_of_ge
  by_cases hi4 : i = 4
  · subst i; exact F_x4_clear hp hc
  · exact F_clear_except hp hentry i hi4

#print axioms E_x4_phase
#print axioms E_top_phase
#print axioms E_top_zone_of_way
#print axioms E_move_to_A
#print axioms E_move_to_F
#print axioms E_step_fixed
#print axioms F_x4_phase
#print axioms F_move_to_A
#print axioms F_step_fixed
end N8Review.Parent2529Moves
