import ClaudeRoot1X4RollingDec3MoveV1
import ClaudeRoot1RollingDec3ComposeV3

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Discharges the `X4Sel → CascadeFixes (readings g) (17/g4/8)` antecedent of
`V2TailOK` on the exact subfamily `X4Clear` (x3 is not a premise: it is
derived from the actual entry), and records the actual continuation
X4 -> 9/g1 when x1 freshly returns. `YTailOKX` replaces that antecedent by
`X4Sel → X4Clear`. Conditional; NOT unconditional Root1 closure.
-/

namespace N8Review.ClaudeRoot1X4Compose

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1RollingV2Select N8Review.ClaudeRoot1RollingCompose
open N8Review.ClaudeRoot1X4Phase N8Review.ClaudeRoot1X4Move

/-- Fresh x1 return at X4: the actual word continues at 9/g1. -/
theorem rx_X4_fixes_via_x1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hs : X4Sel g) (hw : X1W g)
    (hf : CascadeFixes (readings g) (9/g 1/8)) :
    CascadeFixes (readings g) (17/g 4/8) :=
  rn_fixes_of_step
    (parent_step_eq_of_move (R := 17/g 4) (T := 9/g 1) (rx_X4_move_to_x1 hp hE h2 hs hw)) hf

def V2TailOKX (g : Fin 7 → ℝ) : Prop :=
  (V1Sel g → V1Clear g) ∧
  (X4Sel g → X4Clear g) ∧
  (X6Sel g → CascadeFixes (readings g) (81/g 6/8))

def YTailOKX (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOKX g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

theorem rx_tailN_of_X {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (hT : YTailOKX g) : YTailOKN g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKN
  refine ⟨t1, fun h1c h2 => ?_, t3⟩
  obtain ⟨a, b, c⟩ := t2 h1c h2
  unfold V2TailOK
  exact ⟨a, fun s => rx_X4_fixes hp hE h2 s (b s), c⟩

theorem rx_residual_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOKX g) :
    CascadeFixes (readings g) (1/8) :=
  rv_residual_cascade_fixes hp hR hnX (fun hE => rx_tailN_of_X hp hE (hY hE))

theorem rx_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKX g) :
    CascadeFixes (readings g) (1/8) :=
  rv_root1_cascade_fixes_ext hp (fun hR hX hE => rx_tailN_of_X hp hE (h hR hX hE))

#print axioms rx_X4_fixes_via_x1
#print axioms rx_tailN_of_X
#print axioms rx_residual_cascade_fixes
#print axioms rx_root1_cascade_fixes_ext

end N8Review.ClaudeRoot1X4Compose
