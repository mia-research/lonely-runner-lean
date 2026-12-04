import Root1USlowV2RollingDec4V6
import ClaudeRoot1UEntryDec4V1

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Join the exact actual U-entry theorem (which derives
`7*g5<9*g4`) to the V2 actual fixed-or-x1 move analysis. This has no explicit
incoming E guard or x4-clearance assumption. The only remaining split in
this segment is whether x1 is active at V2; equality boundaries are clear.
-/
namespace N8Review.Root1USlowV2RollingDec4V7

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1UEntryDec4V1
open N8Review.Root1USlowV2RollingDec4V6

/-- Full actual-prefix consumer for the V2 landing. The accepted U-entry
implication supplies the E guard; x4 is consequently clear, and the actual
step is fixed or goes to x1's opening. -/
theorem actual_U_V2_then_fixed_or_x1 {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (h1clearU : 65*g 1 ≤ 7*g 6) (hslow2 : 7*g 6 < 65*g 2) :
    IsMove (readings g) (65/g 6/8) (9/g 2/8) ∧
    ((step (readings g) (9/g 2/8) = 9/g 2/8) ∨
     IsMove (readings g) (9/g 2/8) (9/g 1/8)) := by
  have hE : 7*g 5 < 9*g 4 := (ue_U_entry hp hR hEntry h8).2.2.2
  exact V2_actual_fixed_or_x1_move hp hR hEntry h2Y h8 hE h1clearU hslow2

#print axioms actual_U_V2_then_fixed_or_x1
end N8Review.Root1USlowV2RollingDec4V7
