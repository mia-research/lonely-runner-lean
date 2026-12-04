import ClaudeRoot1NextDec3LandingV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the compiler.

Actual moves out of Y = 17/g5 (active candidates only) and the landings:
  x1 blocked (7g5 < 17g1)                 -> V1 = 9/g1  (latest: beats x2 and x6)
  x1 clear, x2 blocked (7g5 < 17g2)       -> V2 = 9/g2  (beats x6)
  x1, x2 clear, x6 lap 7                  -> W  = 57/g6 (then fixed, always)
  x1, x2 clear, x6 lap 8 (63g5 < 17g6)    -> U  = 65/g6
  none blocked                            -> fixed at Y
V1/V2 is the slow reader's return: its first-lap exit, the same law as the
x5 -> x4 -> x3 ladder, now on x2 or x1.
-/

namespace N8Review.ClaudeRoot1NextTail

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLanding

/-! ## Moves out of Y -/

theorem rn_Y_move_to_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (h1 : 7*g 5 < 17*g 1) :
    IsMove (readings g) (17/g 5/8) (9/g 1/8) := by
  have h1p := rn_Y_x1_phase hp h1
  apply parent_move_of_latest_candidate (R := 17/g 5) (T := 9/g 1) 1 h1p.1 ?_ h1p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi1 : i = 1
  · subst i; rw [h1p.2]
  · by_cases hi2 : i = 2
    · subst i
      rw [(rn_Y_x2_phase hp (rn_Y_x2_band_of_way hp hw)).2]
      have hcomp : 9/g 2 ≤ 9/g 1 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 2) (by linarith : (0:ℝ)<g 1)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · by_cases hi6 : i = 6
      · subst i
        rcases rn_Y_x6_band_of_way hp hw with h7 | h8
        · rw [(rn_Y_x6_lap7_phase hp h7).2]
          have hcomp : 57/g 6 ≤ 9/g 1 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 1)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
        · rw [(rn_Y_x6_lap8_phase hp h8).2]
          have hcomp : 65/g 6 ≤ 9/g 1 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 1)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rn_Y_clear_core hp h53 i hi1 hi2 hi6)) hw).elim

theorem rn_Y_move_to_V2 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (h1c : 17*g 1 ≤ 7*g 5) (h2 : 7*g 5 < 17*g 2) :
    IsMove (readings g) (17/g 5/8) (9/g 2/8) := by
  have h2p := rn_Y_x2_phase hp h2
  apply parent_move_of_latest_candidate (R := 17/g 5) (T := 9/g 2) 2 h2p.1 ?_ h2p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi2 : i = 2
  · subst i; rw [h2p.2]
  · by_cases hi1 : i = 1
    · subst i; exact ((not_lt_of_ge (rn_Y_x1_clear hp h1c)) hw).elim
    · by_cases hi6 : i = 6
      · subst i
        rcases rn_Y_x6_band_of_way hp hw with h7 | h8
        · rw [(rn_Y_x6_lap7_phase hp h7).2]
          have hcomp : 57/g 6 ≤ 9/g 2 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 2)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
        · rw [(rn_Y_x6_lap8_phase hp h8).2]
          have hcomp : 65/g 6 ≤ 9/g 2 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 2)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rn_Y_clear_core hp h53 i hi1 hi2 hi6)) hw).elim

theorem rn_Y_move_to_W {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (h1c : 17*g 1 ≤ 7*g 5) (h2c : 17*g 2 ≤ 7*g 5)
    (h7 : 55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5) :
    IsMove (readings g) (17/g 5/8) (57/g 6/8) := by
  have h6p := rn_Y_x6_lap7_phase hp h7
  apply parent_move_of_unique_blocker (R := 17/g 5) (T := 57/g 6) 6 h6p.1 ?_ h6p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi1 : i = 1
    · subst i; exact ((not_lt_of_ge (rn_Y_x1_clear hp h1c)) hw).elim
    · by_cases hi2 : i = 2
      · subst i; exact ((not_lt_of_ge (rn_Y_x2_clear hp h2c)) hw).elim
      · exact ((not_lt_of_ge (rn_Y_clear_core hp h53 i hi1 hi2 hi6)) hw).elim

theorem rn_Y_move_to_U {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (h1c : 17*g 1 ≤ 7*g 5) (h2c : 17*g 2 ≤ 7*g 5)
    (h8 : 63*g 5 < 17*g 6) :
    IsMove (readings g) (17/g 5/8) (65/g 6/8) := by
  have h6p := rn_Y_x6_lap8_phase hp h8
  apply parent_move_of_unique_blocker (R := 17/g 5) (T := 65/g 6) 6 h6p.1 ?_ h6p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi1 : i = 1
    · subst i; exact ((not_lt_of_ge (rn_Y_x1_clear hp h1c)) hw).elim
    · by_cases hi2 : i = 2
      · subst i; exact ((not_lt_of_ge (rn_Y_x2_clear hp h2c)) hw).elim
      · exact ((not_lt_of_ge (rn_Y_clear_core hp h53 i hi1 hi2 hi6)) hw).elim

theorem rn_Y_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (h1c : 17*g 1 ≤ 7*g 5) (h2c : 17*g 2 ≤ 7*g 5)
    (hn7 : ¬(55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5)) (h8 : 17*g 6 ≤ 63*g 5) :
    step (readings g) (17/g 5/8) = 17/g 5/8 := by
  apply parent_step_eq_of_clear (R := 17/g 5)
  intro i
  apply not_lt_of_ge
  by_cases hi1 : i = 1
  · subst i; exact rn_Y_x1_clear hp h1c
  · by_cases hi2 : i = 2
    · subst i; exact rn_Y_x2_clear hp h2c
    · by_cases hi6 : i = 6
      · subst i; exact rn_Y_x6_clear hp hn7 h8
      · exact rn_Y_clear_core hp h53 i hi1 hi2 hi6

#print axioms rn_Y_move_to_V1
#print axioms rn_Y_move_to_V2
#print axioms rn_Y_move_to_W
#print axioms rn_Y_move_to_U
#print axioms rn_Y_step_fixed

end N8Review.ClaudeRoot1NextTail
