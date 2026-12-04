import ClaudeRoot1NextDec3TailV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the compiler.

Fixed points at the slow returns V1 = 9/g1, V2 = 9/g2 and at U = 65/g6, the
compositions from Y and from X, and the extended family theorem

  rn_root1_cascade_fixes_ext :
    Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOK g) →
    CascadeFixes (readings g) (1/8)

`YEntry` is exactly "the actual word from X lands at Y" (directly, or via Z
or W), and `YTailOK` requires only the clearance at whichever of V1/V2/U the
actual step out of Y selects. No counting bridge.
-/

namespace N8Review.ClaudeRoot1NextAssembly

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLanding
open N8Review.ClaudeRoot1NextTail

/-- Clearance at V2 = 9/g2 (x1 clear or tied with x2; x3 window; x4 off lap 2;
x6 off lap 10). x0, x2, x5 are clear automatically given 7g5 < 17g2. -/
def VClear2 (g : Fin 7 → ℝ) : Prop :=
  (9*g 1 ≤ 7*g 2 ∨ g 1 = g 2) ∧ 9*g 3 ≤ 15*g 2 ∧
  ¬(15*g 2 < 9*g 4 ∧ 9*g 4 < 17*g 2) ∧ ¬(79*g 2 < 9*g 6 ∧ 9*g 6 < 81*g 2)

/-- Clearance at V1 = 9/g1. x0, x1, x2, x5 are clear automatically given 7g5 < 17g1. -/
def VClear1 (g : Fin 7 → ℝ) : Prop :=
  9*g 3 ≤ 15*g 1 ∧
  ¬(15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1) ∧ ¬(79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1)

/-- Clearance at U = 65/g6. -/
def UClear (g : Fin 7 → ℝ) : Prop := 65*g 2 ≤ 7*g 6 ∧ 65*g 4 ≤ 15*g 6

theorem rn_V2_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2b : 7*g 5 < 17*g 2) (hV : VClear2 g) :
    step (readings g) (9/g 2/8) = 9/g 2/8 := by
  obtain ⟨hx1, hx3, hx4, hx6⟩ := hV
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  apply parent_step_eq_of_clear (R := 9/g 2)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 2/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 2/8))
    rcases hx1 with h | h
    · apply ratio_clear hpos 0 <;> norm_num <;> linarith
    · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 2/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 2/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8))
    by_cases hle : 9*g 4 ≤ 15*g 2
    · apply ratio_clear hpos 1 <;> norm_num <;> linarith
    · have hhi : 17*g 2 ≤ 9*g 4 := by
        by_contra hh
        apply hx4
        constructor <;> linarith
      apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 2/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(9/g 2/8))
    by_cases hle : 9*g 6 ≤ 79*g 2
    · apply ratio_clear hpos 9 <;> norm_num <;> linarith
    · have hhi : 81*g 2 ≤ 9*g 6 := by
        by_contra hh
        apply hx6
        constructor <;> linarith
      apply ratio_clear hpos 10 <;> norm_num <;> linarith

theorem rn_V1_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h1b : 7*g 5 < 17*g 1) (hV : VClear1 g) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  obtain ⟨hx3, hx4, hx6⟩ := hV
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  apply parent_step_eq_of_clear (R := 9/g 1)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 1/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 1/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8))
    by_cases hle : 9*g 4 ≤ 15*g 1
    · apply ratio_clear hpos 1 <;> norm_num <;> linarith
    · have hhi : 17*g 1 ≤ 9*g 4 := by
        by_contra hh
        apply hx4
        constructor <;> linarith
      apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8))
    by_cases hle : 9*g 6 ≤ 79*g 1
    · apply ratio_clear hpos 9 <;> norm_num <;> linarith
    · have hhi : 81*g 1 ≤ 9*g 6 := by
        by_contra hh
        apply hx6
        constructor <;> linarith
      apply ratio_clear hpos 10 <;> norm_num <;> linarith

theorem rn_U_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hU : UClear g) :
    step (readings g) (65/g 6/8) = 65/g 6/8 := by
  obtain ⟨hx2, hx4⟩ := hU
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  apply parent_step_eq_of_clear (R := 65/g 6)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(65/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(65/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(65/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(65/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(65/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(65/g 6/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(65/g 6/8))
    apply ratio_clear hpos 8 <;> norm_num <;> linarith

/-! ## Compositions -/

/-- Requirement on the step out of Y, by the actual selected branch only. -/
def YTailOK (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1 g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → VClear2 g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

/-- The actual word from a blocked X reaches Y: directly, via Z, or via W. -/
def YEntry (g : Fin 7 → ℝ) : Prop :=
  (X5Band g ∧ (WBand g → 57*g 5 ≤ 17*g 6)) ∨
  (¬ X5Band g ∧ ZBand g ∧ 15*g 6 < 49*g 5) ∨
  (WBand g ∧ (X5Band g → 17*g 6 ≤ 57*g 5) ∧ 57*g 5 < 17*g 6)

theorem rn_fixes_from_Y {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (hT : YTailOK g) :
    CascadeFixes (readings g) (17/g 5/8) := by
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases h1 : 7*g 5 < 17*g 1
  · exact fixes_after_one_move
      (parent_step_eq_of_move (R := 17/g 5) (T := 9/g 1) (rn_Y_move_to_V1 hp h53 h1))
      (rn_V1_step_fixed hp h1 (hT1 h1))
  · have h1c : 17*g 1 ≤ 7*g 5 := le_of_not_lt h1
    by_cases h2 : 7*g 5 < 17*g 2
    · exact fixes_after_one_move
        (parent_step_eq_of_move (R := 17/g 5) (T := 9/g 2) (rn_Y_move_to_V2 hp h53 h1c h2))
        (rn_V2_step_fixed hp h2 (hT2 h1c h2))
    · have h2c : 17*g 2 ≤ 7*g 5 := le_of_not_lt h2
      by_cases h7 : 55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5
      · have h3W : 9*g 6 ≤ 57*g 3 := by linarith [h7.2]
        exact fixes_after_one_move
          (parent_step_eq_of_move (R := 17/g 5) (T := 57/g 6)
            (rn_Y_move_to_W hp h53 h1c h2c h7))
          (rn_W_step_fixed hp h3W h7.2.le)
      · by_cases h8 : 63*g 5 < 17*g 6
        · exact fixes_after_one_move
            (parent_step_eq_of_move (R := 17/g 5) (T := 65/g 6)
              (rn_Y_move_to_U hp h53 h1c h2c h8))
            (rn_U_step_fixed hp (hT3 h2c h8))
        · exact fixes_after_zero_moves
            (rn_Y_step_fixed hp h53 h1c h2c h7 (le_of_not_lt h8))

theorem rn_fixes_from_X {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hnX : ¬ XClear g) (hY : YEntry g → YTailOK g) :
    CascadeFixes (readings g) (9/g 3/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases rn_X_selector hp hnX with ⟨h5, hW, hs⟩ | ⟨h5, hZ, hs⟩ | ⟨hWb, h5, hs⟩
  · have h53 : 9*g 5 ≤ 17*g 3 := h5.2.le
    exact rn_fixes_of_step hs (rn_fixes_from_Y hp h53 (hY (Or.inl ⟨h5, hW⟩)))
  · by_cases hz5 : 15*g 6 < 49*g 5
    · have hZ2 : 9*g 6 < 49*g 3 := hZ.2
      have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 49/g 6) (T := 17/g 5) (rn_Z_move_to_Y hp hZ hz5))
        (rn_fixes_from_Y hp h53 (hY (Or.inr (Or.inl ⟨h5, hZ, hz5⟩)))))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_Z_step_fixed hp hZ (le_of_not_lt hz5)))
  · have hW2 : 9*g 6 < 57*g 3 := hWb.2
    have h3 : 9*g 6 ≤ 57*g 3 := hW2.le
    by_cases hw5 : 57*g 5 < 17*g 6
    · have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 57/g 6) (T := 17/g 5) (rn_W_move_to_Y hp h3 hw5))
        (rn_fixes_from_Y hp h53 (hY (Or.inr (Or.inr ⟨hWb, h5, hw5⟩)))))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_W_step_fixed hp h3 (le_of_not_lt hw5)))

/-- The residual family, entered from the accepted prefix. -/
theorem rn_residual_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOK g) :
    CascadeFixes (readings g) (1/8) :=
  rn_prefix_to_X hp hR (rn_fixes_from_X hp hnX hY)

/-- Extended Root1 family: the accepted theorem plus the residual family.
Conditional; NOT unconditional Root1 closure. -/
theorem rn_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOK g) :
    CascadeFixes (readings g) (1/8) := by
  by_cases hR : ReachesX g
  · by_cases hX : XClear g
    · exact root1_cascade_fixes hp (fun _ => hX)
    · exact rn_residual_cascade_fixes hp hR hX (h hR hX)
  · exact root1_cascade_fixes hp (fun h' => (hR h').elim)

#print axioms rn_V2_step_fixed
#print axioms rn_V1_step_fixed
#print axioms rn_U_step_fixed
#print axioms rn_fixes_from_Y
#print axioms rn_fixes_from_X
#print axioms rn_residual_cascade_fixes
#print axioms rn_root1_cascade_fixes_ext

end N8Review.ClaudeRoot1NextAssembly
