import ClaudeRoot1HistoryPruneDec3V1
import ClaudeRoot1X4FreshRollingDec3ComposeV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

The pruned tail `YTailOKP` drops, from `YTailOKF`, every window that the actual
prefix excludes: W4a (recapture V1), x6 lap 11 at X4, x5 lap 4 and x6 lap 14
at the fresh V1f. Under ReachesX it implies YTailOKF (`hp_tailF_of_P`), and it
is implied by YTailOKF unconditionally (`hp_tailP_of_F`): on the actual
branch the two are equivalent, so the dropped windows are pruned, not new gaps.
Conditional family theorem; NOT Root1 closure.
-/

namespace N8Review.ClaudeRoot1HistoryPruneCompose

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1RollingV2Select N8Review.ClaudeRoot1RollingCompose
open N8Review.ClaudeRoot1X4Phase N8Review.ClaudeRoot1X4Move
open N8Review.ClaudeRoot1X4FreshPhase N8Review.ClaudeRoot1X4FreshCompose
open N8Review.ClaudeRoot1HistoryPrune

def X4TailP (g : Fin 7 → ℝ) : Prop :=
  (¬ X1W g → ¬ X5W g ∧ ¬ X6Wa g) ∧
  (X1W g → 17*g 1 ≤ 9*g 3 ∧ 97*g 1 ≤ 9*g 6 ∧ ¬ F6b g)

def V1ClearP (g : Fin 7 → ℝ) : Prop :=
  ¬ W3 g ∧ ¬ W4b g ∧ ¬ W5 g ∧ ¬ W6a g ∧ ¬ W6b g ∧ ¬ W6c g ∧ ¬ W6d g

def V2TailOKP (g : Fin 7 → ℝ) : Prop :=
  (V1Sel g → V1ClearP g) ∧
  (X4Sel g → X4TailP g) ∧
  (X6Sel g → CascadeFixes (readings g) (81/g 6/8))

def YTailOKP (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOKP g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

theorem hp_X4TailF_of_P {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hT : X4TailP g) : X4TailF g := by
  obtain ⟨a, b⟩ := hT
  unfold X4TailF
  refine ⟨fun hn => ?_, fun hw => ?_⟩
  · obtain ⟨n5, n6a⟩ := a hn
    unfold X4Clear
    exact ⟨hn, n5, n6a, hp_no_X6Wb hp hR⟩
  · obtain ⟨c3, c6, nb⟩ := b hw
    unfold V1fClear
    exact ⟨c3, hp_fresh_x5 hp hR hw, c6, nb, hp_fresh_no_F6c hp hR hw⟩

theorem hp_V1Clear_of_P {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hs : V1Sel g) (hC : V1ClearP g) : V1Clear g := by
  obtain ⟨n3, n4b, n5, na, nb, nc, nd⟩ := hC
  unfold V1Clear
  exact ⟨n3, hp_recap_no_W4a hp hR hs.1 hs.2.1, n4b, n5, na, nb, nc, nd⟩

theorem hp_tailF_of_P {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hT : YTailOKP g) : YTailOKF g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKF
  refine ⟨t1, fun h1c h2 => ?_, t3⟩
  obtain ⟨a, b, c⟩ := t2 h1c h2
  unfold V2TailOKF
  exact ⟨fun s => hp_V1Clear_of_P hp hR s (a s), fun s => hp_X4TailF_of_P hp hR (b s), c⟩

/-- Converse, with no hypothesis: the pruned tail asks nothing extra. -/
theorem hp_tailP_of_F {g : Fin 7 → ℝ} (hT : YTailOKF g) : YTailOKP g := by
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOKP
  refine ⟨t1, fun h1c h2 => ?_, t3⟩
  obtain ⟨a, b, c⟩ := t2 h1c h2
  unfold V2TailOKP
  refine ⟨fun s => ?_, fun s => ?_, c⟩
  · obtain ⟨n3, _, n4b, n5, na, nb, nc, nd⟩ := a s
    exact ⟨n3, n4b, n5, na, nb, nc, nd⟩
  · obtain ⟨u0, u1⟩ := b s
    refine ⟨fun hn => ?_, fun hw => ?_⟩
    · obtain ⟨_, n5, n6a, _⟩ := u0 hn
      exact ⟨n5, n6a⟩
    · obtain ⟨c3, _, c6, nb, _⟩ := u1 hw
      exact ⟨c3, c6, nb⟩

theorem hp_root1_cascade_fixes_ext {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKP g) :
    CascadeFixes (readings g) (1/8) :=
  rf_root1_cascade_fixes_ext hp (fun hR hX hE => hp_tailF_of_P hp hR (h hR hX hE))

#print axioms hp_X4TailF_of_P
#print axioms hp_V1Clear_of_P
#print axioms hp_tailF_of_P
#print axioms hp_tailP_of_F
#print axioms hp_root1_cascade_fixes_ext

end N8Review.ClaudeRoot1HistoryPruneCompose
