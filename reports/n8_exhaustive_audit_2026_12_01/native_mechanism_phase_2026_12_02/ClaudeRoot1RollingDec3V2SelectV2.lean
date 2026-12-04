import ClaudeRoot1RollingDec3V1LandingV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, task RW2-ROOT1-RETURNS). NOT compiled
here; root owns the compiler.

V2 of ClaudeRoot1RollingDec3V2SelectV1 (kept, frozen). Only change: the four
`not_imp.mp` uses (ambiguous under the opened namespaces; root diagnostic,
lines 41, 46, 50, 57 of V1) are written `_root_.not_imp.mp`. Namespace,
statements and all other proof text unchanged.

Actual selector at V2 = 9/g2 among the ACTIVE candidates only
(x1: 9/g1, x4: 17/g4, x6: 81/g6), with ties as non-strict comparisons:
  V1Sel : B1 ∧ (B4 → 17g1 ≤ 9g4) ∧ (B6 → 9g1 ≤ g6)
  X4Sel : B4 ∧ (B1 → 9g4 ≤ 17g1) ∧ (B6 → 81g4 ≤ 17g6)
  X6Sel : B6 ∧ (B1 → g6 ≤ 9g1)   ∧ (B4 → 17g6 ≤ 81g4)
Some selector holds whenever a candidate is active (`rv_V2_selector`); each
selector gives the actual IsMove. `rv_fixes_from_V2` composes V2 -> V1 (fixed
under V1Clear) and keeps the x4 / x6 continuations as explicit hypotheses.
-/

namespace N8Review.ClaudeRoot1RollingV2Select

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing

def V1Sel (g : Fin 7 → ℝ) : Prop :=
  B1 g ∧ (B4 g → 17*g 1 ≤ 9*g 4) ∧ (B6 g → 9*g 1 ≤ g 6)
def X4Sel (g : Fin 7 → ℝ) : Prop :=
  B4 g ∧ (B1 g → 9*g 4 ≤ 17*g 1) ∧ (B6 g → 81*g 4 ≤ 17*g 6)
def X6Sel (g : Fin 7 → ℝ) : Prop :=
  B6 g ∧ (B1 g → g 6 ≤ 9*g 1) ∧ (B4 g → 17*g 6 ≤ 81*g 4)

theorem rv_V2_selector {g : Fin 7 → ℝ} (hany : B1 g ∨ B4 g ∨ B6 g) :
    V1Sel g ∨ X4Sel g ∨ X6Sel g := by
  by_cases b1 : B1 g
  · by_cases c14 : B4 g → 17*g 1 ≤ 9*g 4
    · by_cases c16 : B6 g → 9*g 1 ≤ g 6
      · exact Or.inl ⟨b1, c14, c16⟩
      · obtain ⟨b6, h⟩ := _root_.not_imp.mp c16
        have h' : g 6 < 9*g 1 := lt_of_not_ge h
        refine Or.inr (Or.inr ⟨b6, fun _ => h'.le, fun b4 => ?_⟩)
        have := c14 b4
        linarith
    · obtain ⟨b4, h⟩ := _root_.not_imp.mp c14
      have h' : 9*g 4 < 17*g 1 := lt_of_not_ge h
      by_cases c46 : B6 g → 81*g 4 ≤ 17*g 6
      · exact Or.inr (Or.inl ⟨b4, fun _ => h'.le, c46⟩)
      · obtain ⟨b6, k⟩ := _root_.not_imp.mp c46
        have k' : 17*g 6 < 81*g 4 := lt_of_not_ge k
        refine Or.inr (Or.inr ⟨b6, fun _ => ?_, fun _ => k'.le⟩)
        linarith
  · by_cases b4 : B4 g
    · by_cases c46 : B6 g → 81*g 4 ≤ 17*g 6
      · exact Or.inr (Or.inl ⟨b4, fun h => (b1 h).elim, c46⟩)
      · obtain ⟨b6, k⟩ := _root_.not_imp.mp c46
        exact Or.inr (Or.inr ⟨b6, fun h => (b1 h).elim, fun _ => (lt_of_not_ge k).le⟩)
    · by_cases b6 : B6 g
      · exact Or.inr (Or.inr ⟨b6, fun h => (b1 h).elim, fun h => (b4 h).elim⟩)
      · rcases hany with h | h | h
        · exact (b1 h).elim
        · exact (b4 h).elim
        · exact (b6 h).elim

theorem rv_V2_move_to_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2) (hs : V1Sel g) :
    IsMove (readings g) (9/g 2/8) (9/g 1/8) := by
  obtain ⟨b1, s4, s6⟩ := hs
  have h1p := rv_V2_x1_phase hp b1
  apply parent_move_of_latest_candidate (R := 9/g 2) (T := 9/g 1) 1 h1p.1 ?_ h1p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi1 : i = 1
  · subst i; rw [h1p.2]
  · by_cases hi4 : i = 4
    · subst i
      have b4 := rv_V2_x4_band hp h2 hw
      rw [(rv_V2_x4_phase hp b4).2]
      have hc := s4 b4
      have hcomp : 17/g 4 ≤ 9/g 1 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 4) (by linarith : (0:ℝ)<g 1)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · by_cases hi6 : i = 6
      · subst i
        have b6 := rv_V2_x6_band hp h2 hw
        rw [(rv_V2_x6_phase hp b6).2]
        have hc := s6 b6
        have hcomp : 81/g 6 ≤ 9/g 1 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 1)]
          linarith
        exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rv_V2_clear_core hp h2 h3f i hi1 hi4 hi6)) hw).elim

theorem rv_V2_move_to_X4 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2) (hs : X4Sel g) :
    IsMove (readings g) (9/g 2/8) (17/g 4/8) := by
  obtain ⟨b4, s1, s6⟩ := hs
  have h4p := rv_V2_x4_phase hp b4
  apply parent_move_of_latest_candidate (R := 9/g 2) (T := 17/g 4) 4 h4p.1 ?_ h4p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi4 : i = 4
  · subst i; rw [h4p.2]
  · by_cases hi1 : i = 1
    · subst i
      have b1 := rv_V2_x1_band hp hw
      rw [(rv_V2_x1_phase hp b1).2]
      have hc := s1 b1
      have hcomp : 9/g 1 ≤ 17/g 4 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 1) (by linarith : (0:ℝ)<g 4)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · by_cases hi6 : i = 6
      · subst i
        have b6 := rv_V2_x6_band hp h2 hw
        rw [(rv_V2_x6_phase hp b6).2]
        have hc := s6 b6
        have hcomp : 81/g 6 ≤ 17/g 4 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 4)]
          linarith
        exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rv_V2_clear_core hp h2 h3f i hi1 hi4 hi6)) hw).elim

theorem rv_V2_move_to_X6 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2) (hs : X6Sel g) :
    IsMove (readings g) (9/g 2/8) (81/g 6/8) := by
  obtain ⟨b6, s1, s4⟩ := hs
  have h6p := rv_V2_x6_phase hp b6
  apply parent_move_of_latest_candidate (R := 9/g 2) (T := 81/g 6) 6 h6p.1 ?_ h6p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi6 : i = 6
  · subst i; rw [h6p.2]
  · by_cases hi1 : i = 1
    · subst i
      have b1 := rv_V2_x1_band hp hw
      rw [(rv_V2_x1_phase hp b1).2]
      have hc := s1 b1
      have hcomp : 9/g 1 ≤ 81/g 6 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 1) (by linarith : (0:ℝ)<g 6)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · by_cases hi4 : i = 4
      · subst i
        have b4 := rv_V2_x4_band hp h2 hw
        rw [(rv_V2_x4_phase hp b4).2]
        have hc := s4 b4
        have hcomp : 17/g 4 ≤ 81/g 6 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 4) (by linarith : (0:ℝ)<g 6)]
          linarith
        exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rv_V2_clear_core hp h2 h3f i hi1 hi4 hi6)) hw).elim

/-- Requirement on the step out of V2, by the actual selected branch only. -/
def V2TailOK (g : Fin 7 → ℝ) : Prop :=
  (V1Sel g → V1Clear g) ∧
  (X4Sel g → CascadeFixes (readings g) (17/g 4/8)) ∧
  (X6Sel g → CascadeFixes (readings g) (81/g 6/8))

theorem rv_fixes_from_V2 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h1c : 17*g 1 ≤ 7*g 5) (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2)
    (hT : V2TailOK g) : CascadeFixes (readings g) (9/g 2/8) := by
  obtain ⟨t1, t4, t6⟩ := hT
  by_cases hany : B1 g ∨ B4 g ∨ B6 g
  · rcases rv_V2_selector hany with s | s | s
    · exact fixes_after_one_move
        (parent_step_eq_of_move (R := 9/g 2) (T := 9/g 1) (rv_V2_move_to_V1 hp h2 h3f s))
        (rv_V1_step_fixed hp h2 h1c s.1 (t1 s))
    · exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 9/g 2) (T := 17/g 4) (rv_V2_move_to_X4 hp h2 h3f s))
        (t4 s)
    · exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 9/g 2) (T := 81/g 6) (rv_V2_move_to_X6 hp h2 h3f s))
        (t6 s)
  · exact fixes_after_zero_moves (rv_V2_step_fixed hp h2 h3f
      (fun h => hany (Or.inl h)) (fun h => hany (Or.inr (Or.inl h)))
      (fun h => hany (Or.inr (Or.inr h))))

#print axioms rv_V2_selector
#print axioms rv_V2_move_to_V1
#print axioms rv_V2_move_to_X4
#print axioms rv_V2_move_to_X6
#print axioms rv_fixes_from_V2

end N8Review.ClaudeRoot1RollingV2Select
