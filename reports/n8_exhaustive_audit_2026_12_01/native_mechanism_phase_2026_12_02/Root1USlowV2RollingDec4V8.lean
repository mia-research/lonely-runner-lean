import Root1USlowV2RollingDec4V5

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Thin composition over the accepted V5 actual V2
selector core: the complementary slow2 branch has the actual U→V2 move and
then either a fixed V2 step or the actual x1 opening. Incoming E guard remains
a premise at this layer; the next module derives it from the accepted actual
U-entry theorem. -/
namespace N8Review.Root1USlowV2RollingDec4V8

/-- Actual U→V2 followed by its V2 fixed-or-x1 selector. -/
theorem U_V2_then_fixed_or_x1 {g : Fin 7 → ℝ}
    (hp : N8Review.Root1EndpointSlowTransfer.Root1Domain g)
    (hR : N8Review.ClaudeRoot1Dec3Handover.ReachesX g)
    (hEntry : N8Review.ClaudeRoot1NextAssemblyV2.YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hE : 7*g 5 < 9*g 4) (h1clearU : 65*g 1 ≤ 7*g 6)
    (hslow2 : 7*g 6 < 65*g 2) :
    Fresh.Cascade.IsMove (N8Review.Parent2529CascadeV3.readings g)
      (65/g 6/8) (9/g 2/8) ∧
    ((Fresh.Cascade.step (N8Review.Parent2529CascadeV3.readings g) (9/g 2/8) = 9/g 2/8) ∨
      Fresh.Cascade.IsMove (N8Review.Parent2529CascadeV3.readings g)
        (9/g 2/8) (9/g 1/8)) := by
  have h4U := N8Review.Root1Cell0RollingDec3V2.actual_Y_entry_U_x4_clear hR hEntry h8
  have hU := N8Review.Root1USlowReturnRollingDec3V2.U_move_to_V2 hp h4U h1clearU hslow2
  have hnext := N8Review.Root1USlowV2RollingDec4V5.V2_actual_fixed_or_x1_move
    hp hR hEntry h2Y h8 hE h1clearU hslow2
  exact ⟨hU,hnext⟩

#print axioms U_V2_then_fixed_or_x1
end N8Review.Root1USlowV2RollingDec4V8
