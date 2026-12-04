import ClaudeRoot1RollingDec3V2SelectV2

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, task RW2-ROOT1-RETURNS). NOT compiled
here; root owns the compiler.

V3 of ClaudeRoot1RollingDec3ComposeV1 / root's doc-only ComposeV2 (both kept,
frozen). Only change from ComposeV2: imports ClaudeRoot1RollingDec3V2SelectV2.
Namespace and proof content unchanged.

Composition of the new V2 continuation into the accepted Y / X / Root1 chain.
`YTailOKN` is `YTailOKR` with its V2 clause (`VClear2R`, i.e. x1, x4, x6 all
clear at V2) replaced by `V2TailOK` (the actual selected step out of V2).
`rv_tailN_of_R` shows `YTailOKR → YTailOKN`, so the new family theorem
contains the accepted `rn_root1_cascade_fixes_ext_R` hypothesis; strictness is not proved.
Conditional; NOT unconditional Root1 closure. No counting bridge.
-/

namespace N8Review.ClaudeRoot1RollingCompose

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLandingV2
open N8Review.ClaudeRoot1NextTailV2 N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1RollingV2Select

def YTailOKN (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOK g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

theorem rv_fixes_from_Y {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h53 : 9*g 5 ≤ 17*g 3) (hT : YTailOKN g) :
    CascadeFixes (readings g) (17/g 5/8) := by
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases h1 : 7*g 5 < 17*g 1
  · have hV1 : VClear1 g := by
      obtain ⟨a, b⟩ := hT1 h1
      unfold VClear1
      exact ⟨rn_slow_x3_face hp hE h1u h1, a, b⟩
    exact fixes_after_one_move
      (parent_step_eq_of_move (R := 17/g 5) (T := 9/g 1) (rn_Y_move_to_V1 hp h53 h1))
      (rn_V1_step_fixed hp h1 hV1)
  · have h1c : 17*g 1 ≤ 7*g 5 := le_of_not_gt h1
    by_cases h2 : 7*g 5 < 17*g 2
    · exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 17/g 5) (T := 9/g 2) (rn_Y_move_to_V2 hp h53 h1c h2))
        (rv_fixes_from_V2 hp h1c h2 (rn_slow_x3_face hp hE h2u h2) (hT2 h1c h2))
    · have h2c : 17*g 2 ≤ 7*g 5 := le_of_not_gt h2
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
            (rn_Y_step_fixed hp h53 h1c h2c h7 (le_of_not_gt h8))

theorem rv_fixes_from_X {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hnX : ¬ XClear g) (hY : YEntry g → YTailOKN g) :
    CascadeFixes (readings g) (9/g 3/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases rn_X_selector hp hnX with ⟨h5, hW, hs⟩ | ⟨h5, hZ, hs⟩ | ⟨hWb, h5, hs⟩
  · have h53 : 9*g 5 ≤ 17*g 3 := h5.2.le
    have hE : YEntry g := Or.inl ⟨h5, hW⟩
    exact rn_fixes_of_step hs (rv_fixes_from_Y hp hE h53 (hY hE))
  · by_cases hz5 : 15*g 6 < 49*g 5
    · have hZ2 : 9*g 6 < 49*g 3 := hZ.2
      have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      have hE : YEntry g := Or.inr (Or.inl ⟨h5, hZ, hz5⟩)
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 49/g 6) (T := 17/g 5) (rn_Z_move_to_Y hp hZ hz5))
        (rv_fixes_from_Y hp hE h53 (hY hE)))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_Z_step_fixed hp hZ (le_of_not_gt hz5)))
  · have hW2 : 9*g 6 < 57*g 3 := hWb.2
    have h3 : 9*g 6 ≤ 57*g 3 := hW2.le
    by_cases hw5 : 57*g 5 < 17*g 6
    · have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      have hE : YEntry g := Or.inr (Or.inr ⟨hWb, h5, hw5⟩)
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 57/g 6) (T := 17/g 5) (rn_W_move_to_Y hp h3 hw5))
        (rv_fixes_from_Y hp hE h53 (hY hE)))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_W_step_fixed hp h3 (le_of_not_gt hw5)))

theorem rv_residual_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOKN g) :
    CascadeFixes (readings g) (1/8) :=
  rn_prefix_to_X hp hR (rv_fixes_from_X hp hnX hY)

theorem rv_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKN g) :
    CascadeFixes (readings g) (1/8) := by
  by_cases hR : ReachesX g
  · by_cases hX : XClear g
    · exact root1_cascade_fixes hp (fun _ => hX)
    · exact rv_residual_cascade_fixes hp hR hX (h hR hX)
  · exact root1_cascade_fixes hp (fun h' => (hR h').elim)

/-- The accepted reduced tail implies the new one; strictness is not asserted. -/
theorem rv_tailN_of_R {g : Fin 7 → ℝ} (hT : YTailOKR g) : YTailOKN g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKN
  refine ⟨t1, fun h1c h2 => ?_, t3⟩
  obtain ⟨x1, x4, x6⟩ := t2 h1c h2
  unfold V2TailOK
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exfalso
    obtain ⟨⟨a, b⟩, _, _⟩ := s
    rcases x1 with h | h
    · linarith
    · linarith
  · exact (x4 s.1).elim
  · exact (x6 s.1).elim

#print axioms rv_fixes_from_Y
#print axioms rv_fixes_from_X
#print axioms rv_residual_cascade_fixes
#print axioms rv_root1_cascade_fixes_ext
#print axioms rv_tailN_of_R

end N8Review.ClaudeRoot1RollingCompose
