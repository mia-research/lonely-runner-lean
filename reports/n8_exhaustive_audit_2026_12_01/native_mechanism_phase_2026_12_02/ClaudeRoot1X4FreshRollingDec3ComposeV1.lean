import ClaudeRoot1X4FreshRollingDec3PhaseV1
import ClaudeRoot1RollingDec3ComposeV3

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Y -> V2 -> X4 -> V1f = 9/g1 (fresh x1): the actual word stops at V1f on the
exact subfamily V1fClear (`rf_X4_fixes_fresh`). With the accepted X4Clear
landing this gives the X4 antecedent of V2TailOK on `X4TailF`:
  (¬X1W → X4Clear) ∧ (X1W → V1fClear)  — inequalities in g only.
Family theorem `rf_root1_cascade_fixes_ext`; conditional; NOT Root1 closure;
no strictness claimed.
-/

namespace N8Review.ClaudeRoot1X4FreshCompose

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1RollingV2Select N8Review.ClaudeRoot1RollingCompose
open N8Review.ClaudeRoot1X4Phase N8Review.ClaudeRoot1X4Move
open N8Review.ClaudeRoot1X4FreshPhase

theorem rf_X4_fixes_fresh {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hs : X4Sel g) (hw : X1W g) (hC : V1fClear g) :
    CascadeFixes (readings g) (17/g 4/8) :=
  rn_fixes_of_step
    (parent_step_eq_of_move (R := 17/g 4) (T := 9/g 1) (rx_X4_move_to_x1 hp hE h2 hs hw))
    (fixes_after_zero_moves (rf_step_fixed hp hs.1 hw (rx_x1_fresh hp hs hw) hC))

def X4TailF (g : Fin 7 → ℝ) : Prop := (¬ X1W g → X4Clear g) ∧ (X1W g → V1fClear g)

theorem rf_X4_fixes_all {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hs : X4Sel g) (hT : X4TailF g) :
    CascadeFixes (readings g) (17/g 4/8) := by
  obtain ⟨t0, t1⟩ := hT
  by_cases hw : X1W g
  · exact rf_X4_fixes_fresh hp hE h2 hs hw (t1 hw)
  · exact rx_X4_fixes hp hE h2 hs (t0 hw)

def V2TailOKF (g : Fin 7 → ℝ) : Prop :=
  (V1Sel g → V1Clear g) ∧
  (X4Sel g → X4TailF g) ∧
  (X6Sel g → CascadeFixes (readings g) (81/g 6/8))

def YTailOKF (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOKF g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

theorem rf_tailN_of_F {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (hT : YTailOKF g) : YTailOKN g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKN
  refine ⟨t1, fun h1c h2 => ?_, t3⟩
  obtain ⟨a, b, c⟩ := t2 h1c h2
  unfold V2TailOK
  exact ⟨a, fun s => rf_X4_fixes_all hp hE h2 s (b s), c⟩

theorem rf_residual_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOKF g) :
    CascadeFixes (readings g) (1/8) :=
  rv_residual_cascade_fixes hp hR hnX (fun hE => rf_tailN_of_F hp hE (hY hE))

theorem rf_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKF g) :
    CascadeFixes (readings g) (1/8) :=
  rv_root1_cascade_fixes_ext hp (fun hR hX hE => rf_tailN_of_F hp hE (h hR hX hE))

#print axioms rf_X4_fixes_fresh
#print axioms rf_X4_fixes_all
#print axioms rf_tailN_of_F
#print axioms rf_residual_cascade_fixes
#print axioms rf_root1_cascade_fixes_ext

end N8Review.ClaudeRoot1X4FreshCompose
