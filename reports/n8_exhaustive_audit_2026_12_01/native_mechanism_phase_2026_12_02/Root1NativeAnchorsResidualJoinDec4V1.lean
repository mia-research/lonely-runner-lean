import Root1NativeAnchorsDec4V5
import Root1ResidualJoinDec3V3

/-! Rules: 1, 7, 13, 16, 18, 22.
[PROVISIONAL: covering] Consumer join only: the six exact saved open sorted
residual cells for parent 1 map through the already checked
`root1_domain_of_saved_cell` to the closed normalized `Root1Domain`, then use
the accepted native-anchor closure. This does not infer closed cell faces from
open cells. Inclusive parent-domain faces are covered separately by the
closed-domain theorem itself, which accepts `Root1Domain` directly.
-/
namespace N8Review.Root1NativeAnchorsResidualJoinDec4V1

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1EndpointSlowTransfer
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1NativeAnchorsDec4V5

/-- [PROVISIONAL: covering] All six exact saved open sorted cells for parent 1
feed the closed normalized-domain native-anchor theorem. -/
theorem saved_six_cells_cascade_fixes {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g) : CascadeFixes (readings g) (1/8) :=
  root1_closed_domain_cascade_fixes (root1_domain_of_saved_cell hc)

/-- The inclusive faces of the whole normalized parent box use the closed
Root1Domain theorem directly; this is stronger and differently scoped than the
saved open-cell membership join. -/
theorem closed_parent_domain_cascade_fixes {g : Fin 7 → ℝ}
    (hp : Root1Domain g) : CascadeFixes (readings g) (1/8) :=
  root1_closed_domain_cascade_fixes hp

#print axioms saved_six_cells_cascade_fixes
#print axioms closed_parent_domain_cascade_fixes
end N8Review.Root1NativeAnchorsResidualJoinDec4V1
