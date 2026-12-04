import ClaudeRoot1YSlow1Dec4WGV1
import ClaudeRoot1YSlow1Dec4XFAV1

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

First Y slow return, whole branch: Root1Domain, ReachesX, YEntry,
x1 active at Y (`h1 : 7g5 < 17g1`). No VClear1R premise, no U assembly,
no x3-window premise. Dispatch on [this package] `ys_entry`:
  * W (A-direct, E)  → `ysw_fixes_V1`;
  * X5 on the G route → `ysxg_fixes_V1 (ysxg_of …)`;
  * X5, A-direct, F  → `ysxfa_fixes_V1`.
Then [L] `rn_Y_move_to_V1` lifts the 9/g1 fixes to the Y instant 17/g5.
-/

namespace N8Review.ClaudeRoot1YSlow1Compose

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.ClaudeRoot1YSlow1
open N8Review.ClaudeRoot1YSlow1WG
open N8Review.ClaudeRoot1YSlow1XFA

theorem ys_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (h1 : 7*g 5 < 17*g 1) :
    CascadeFixes (readings g) (9/g 1/8) := by
  rcases ys_entry hp hR hE h1 with hw | ⟨x1, x2, hG, hA⟩ | ⟨x1, x2, ⟨f1, f2, f3⟩, a1, a2⟩
  · exact ysw_fixes_V1 hp hE h1 hw
  · exact ysxg_fixes_V1 hp hE h1 (ysxg_of hp x1 x2 hG hA)
  · exact ysxfa_fixes_V1 hp hE ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩

/-- The first Y slow return: the cascade from the Y instant 17/g5 fixes. -/
theorem ys_Y_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (h1 : 7*g 5 < 17*g 1) :
    CascadeFixes (readings g) (17/g 5/8) :=
  rn_fixes_of_step
    (parent_step_eq_of_move (R := 17/g 5) (T := 9/g 1)
      (rn_Y_move_to_V1 hp (y_core_clear_from_actual_entry hp hE) h1))
    (ys_fixes_V1 hp hR hE h1)

#print axioms ys_fixes_V1
#print axioms ys_Y_fixes

end N8Review.ClaudeRoot1YSlow1Compose
