import Root1USlowV2RollingDec4V10
import ClaudeRoot1UEntryDec4V1

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Actual-prefix join: accepted U-entry derives the
strict E guard, so the V5 slow landing selector composes with a true actual
U→V2 move and returns either a fixed V2 point or x1's actual next opening.
-/
namespace N8Review.Root1USlowV2RollingDec4V11

/-- Full actual-prefix U→V2 then fixed-or-x1 result, with E guard discharged
by the accepted history theorem. -/
theorem actual_U_V2_then_fixed_or_x1 {g : Fin 7 → ℝ}
    (hp : N8Review.Root1EndpointSlowTransfer.Root1Domain g)
    (hR : N8Review.ClaudeRoot1Dec3Handover.ReachesX g)
    (hEntry : N8Review.ClaudeRoot1NextAssemblyV2.YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (h1clearU : 65*g 1 ≤ 7*g 6) (hslow2 : 7*g 6 < 65*g 2) :
    Fresh.Cascade.IsMove (N8Review.Parent2529CascadeV3.readings g)
      (65/g 6/8) (9/g 2/8) ∧
    ((Fresh.Cascade.step (N8Review.Parent2529CascadeV3.readings g) (9/g 2/8) = 9/g 2/8) ∨
      Fresh.Cascade.IsMove (N8Review.Parent2529CascadeV3.readings g)
        (9/g 2/8) (9/g 1/8)) := by
  have hE : 7*g 5 < 9*g 4 :=
    (N8Review.ClaudeRoot1UEntry.ue_U_entry hp hR hEntry h8).2.2.2
  exact N8Review.Root1USlowV2RollingDec4V10.U_V2_then_fixed_or_x1
    hp hR hEntry h2Y h8 hE h1clearU hslow2

#print axioms actual_U_V2_then_fixed_or_x1
end N8Review.Root1USlowV2RollingDec4V11
