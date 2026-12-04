import Root1ResidualJoinDec3V3
import ClaudeRoot1NextDec3AssemblyV3

/-! [PROVISIONAL: covering] Apply the accepted Root1 extended mechanism to
all six exact saved open cells for parent 1. The domain inclusion is inherited
from the checked exact cell definitions; unresolved conditional premise stays
explicit. -/
namespace N8Review.Root1ResidualJoinDec3ExtendedV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Root1ResidualJoinDec3V3
open N8Review.ClaudeRoot1NextAssemblyV2

/-- [PROVISIONAL: covering] Exact saved-cell consumer for the extended
conditional Root1 mechanism. This does not discharge its premise. -/
theorem saved_cell_extended_consumer {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOK g) :
    CascadeFixes (readings g) (1/8) :=
  rn_root1_cascade_fixes_ext (root1_domain_of_saved_cell hc) h

#print axioms saved_cell_extended_consumer
end N8Review.Root1ResidualJoinDec3ExtendedV1
