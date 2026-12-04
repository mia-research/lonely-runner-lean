import ClaudeRoot1UEntryDec4V1
import Root1USlowLandingRollingDec3V4
import ClaudeRoot1X4FreshRollingDec3ComposeV2

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

DEPENDS ON `Root1USlowLandingRollingDec3V4` (band worker), which root has not
yet checked. Its `V1_clear_except_x4` is the named all-other-reader lemma;
it is imported, not duplicated. If root changes that module, this file is
re-staged against the successor.

Actual terminal: Y → U = 65/g6 → V1 = 9/g1 with x1 active at U. All readers
except x4 clear at V1 [band V4]; x4 clear at V1 [`ue_V1_x4_clear`, from the
actual U entry]. Hence V1 is a fixed point, reached from the actual history.
No assumed fixed point, no opaque universal premise.

Family theorem: `YTailOKFU` is `YTailOKF` (accepted FreshComposeV2) with its U
clause restricted to x1 clear at U (`65g1 ≤ 7g6`). `ue_tailFU_of_F` gives
YTailOKF → YTailOKFU. Strictness / nonemptiness of the discharged case is NOT
claimed. Conditional; NOT Root1 closure.
-/

namespace N8Review.ClaudeRoot1UEntryTerminal

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLandingV2
open N8Review.ClaudeRoot1NextTailV2 N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1RollingV2Select N8Review.ClaudeRoot1RollingCompose
open N8Review.ClaudeRoot1X4Phase N8Review.ClaudeRoot1X4Move
open N8Review.ClaudeRoot1X4FreshPhase N8Review.ClaudeRoot1X4FreshCompose
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.Root1USlowLandingRollingDec3V4
open N8Review.ClaudeRoot1UEntry

/-- V1 = 9/g1 after the actual U event with x1 active at U is a fixed point. -/
theorem ue_V1_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (h2Y : 17*g 2 ≤ 7*g 5)
    (hU : 63*g 5 < 17*g 6) (hslow1 : 7*g 6 < 65*g 1) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  have hrest := V1_clear_except_x4 hp hR hE h2Y hU hslow1
  have hx4 := ue_V1_x4_clear hp hR hE h2Y hU hslow1
  apply parent_step_eq_of_clear (R := 9/g 1)
  intro i
  by_cases hi : i = 4
  · subst i
    exact not_lt_of_ge hx4
  · exact not_lt_of_ge (hrest i hi)

/-- The cascade from U fixes: U → V1, then V1 fixed. -/
theorem ue_U_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (h2Y : 17*g 2 ≤ 7*g 5)
    (hU : 63*g 5 < 17*g 6) (hslow1 : 7*g 6 < 65*g 1) :
    CascadeFixes (readings g) (65/g 6/8) :=
  fixes_after_one_move
    (parent_step_eq_of_move (R := 65/g 6) (T := 9/g 1)
      (U_move_to_V1 hp (actual_Y_entry_U_x4_clear hR hE hU) hslow1))
    (ue_V1_step_fixed hp hR hE h2Y hU hslow1)

/-- The cascade from Y fixes on the actual Y → U → V1 branch. -/
theorem ue_Y_fixes_U_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (h2Y : 17*g 2 ≤ 7*g 5)
    (hU : 63*g 5 < 17*g 6) (hslow1 : 7*g 6 < 65*g 1) :
    CascadeFixes (readings g) (17/g 5/8) := by
  have h53 : 9*g 5 ≤ 17*g 3 := y_core_clear_from_actual_entry hp hE
  have h1Y : 17*g 1 ≤ 7*g 5 := by
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    linarith
  exact rn_fixes_of_step
    (parent_step_eq_of_move (R := 17/g 5) (T := 65/g 6)
      (rn_Y_move_to_U hp h53 h1Y h2Y hU))
    (ue_U_fixes_V1 hp hR hE h2Y hU hslow1)

def YTailOKFU (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOKF g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → 65*g 1 ≤ 7*g 6 → UClear g)

/-- The accepted tail implies the new one (weakening only). -/
theorem ue_tailFU_of_F {g : Fin 7 → ℝ} (hT : YTailOKF g) : YTailOKFU g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKFU
  exact ⟨t1, t2, fun h2c h8 _ => t3 h2c h8⟩

theorem ue_fixes_from_Y {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (h53 : 9*g 5 ≤ 17*g 3) (hT : YTailOKFU g) :
    CascadeFixes (readings g) (17/g 5/8) := by
  obtain ⟨t1, t2, t3⟩ := hT
  by_cases hc : 17*g 2 ≤ 7*g 5 ∧ 63*g 5 < 17*g 6 ∧ 7*g 6 < 65*g 1
  · exact ue_Y_fixes_U_V1 hp hR hE hc.1 hc.2.1 hc.2.2
  · have hF : YTailOKF g := by
      unfold YTailOKF
      refine ⟨t1, t2, fun h2c h8 => t3 h2c h8 ?_⟩
      by_contra hn
      exact hc ⟨h2c, h8, lt_of_not_ge hn⟩
    exact rv_fixes_from_Y hp hE h53 (rf_tailN_of_F hp hE hF)

theorem ue_fixes_from_X {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hnX : ¬ XClear g) (hY : YEntry g → YTailOKFU g) :
    CascadeFixes (readings g) (9/g 3/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases rn_X_selector hp hnX with ⟨h5, hW, hs⟩ | ⟨h5, hZ, hs⟩ | ⟨hWb, h5, hs⟩
  · have h53 : 9*g 5 ≤ 17*g 3 := h5.2.le
    have hE : YEntry g := Or.inl ⟨h5, hW⟩
    exact rn_fixes_of_step hs (ue_fixes_from_Y hp hR hE h53 (hY hE))
  · by_cases hz5 : 15*g 6 < 49*g 5
    · have hZ2 : 9*g 6 < 49*g 3 := hZ.2
      have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      have hE : YEntry g := Or.inr (Or.inl ⟨h5, hZ, hz5⟩)
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 49/g 6) (T := 17/g 5) (rn_Z_move_to_Y hp hZ hz5))
        (ue_fixes_from_Y hp hR hE h53 (hY hE)))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_Z_step_fixed hp hZ (le_of_not_gt hz5)))
  · have hW2 : 9*g 6 < 57*g 3 := hWb.2
    have h3 : 9*g 6 ≤ 57*g 3 := hW2.le
    by_cases hw5 : 57*g 5 < 17*g 6
    · have h53 : 9*g 5 ≤ 17*g 3 := by linarith
      have hE : YEntry g := Or.inr (Or.inr ⟨hWb, h5, hw5⟩)
      exact rn_fixes_of_step hs (rn_fixes_of_step
        (parent_step_eq_of_move (R := 57/g 6) (T := 17/g 5) (rn_W_move_to_Y hp h3 hw5))
        (ue_fixes_from_Y hp hR hE h53 (hY hE)))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_W_step_fixed hp h3 (le_of_not_gt hw5)))

theorem ue_residual_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOKFU g) :
    CascadeFixes (readings g) (1/8) :=
  rn_prefix_to_X hp hR (ue_fixes_from_X hp hR hnX hY)

theorem ue_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKFU g) :
    CascadeFixes (readings g) (1/8) := by
  by_cases hR : ReachesX g
  · by_cases hX : XClear g
    · exact root1_cascade_fixes hp (fun _ => hX)
    · exact ue_residual_cascade_fixes hp hR hX (h hR hX)
  · exact root1_cascade_fixes hp (fun h' => (hR h').elim)

#print axioms ue_V1_step_fixed
#print axioms ue_U_fixes_V1
#print axioms ue_Y_fixes_U_V1
#print axioms ue_tailFU_of_F
#print axioms ue_fixes_from_Y
#print axioms ue_fixes_from_X
#print axioms ue_residual_cascade_fixes
#print axioms ue_root1_cascade_fixes_ext

end N8Review.ClaudeRoot1UEntryTerminal
