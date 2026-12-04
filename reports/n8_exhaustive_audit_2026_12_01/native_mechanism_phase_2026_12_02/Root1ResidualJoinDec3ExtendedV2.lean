import Root1ResidualJoinDec3V3
import ClaudeRoot1NextDec3ReachabilityV2

/-! [PROVISIONAL: covering] Exact saved-cell consumers for the accepted
extended Root1 mechanisms. This module transfers only the saved-cell domain
inclusion; all mechanism premises remain explicit. -/
namespace N8Review.Root1ResidualJoinDec3ExtendedV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability

/-- [PROVISIONAL: covering] Apply the accepted extended theorem at any exact
saved point under its full conditional tail premise. -/
theorem saved_cell_extended_consumer {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOK g) :
    CascadeFixes (readings g) (1/8) :=
  rn_root1_cascade_fixes_ext (root1_domain_of_saved_cell hc) h

/-- [PROVISIONAL: covering] Apply the accepted reduced-tail theorem at any
exact saved point; the x3 tail face is derived internally from YEntry. -/
theorem saved_cell_extended_reduced_consumer {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKR g) :
    CascadeFixes (readings g) (1/8) :=
  rn_root1_cascade_fixes_ext_R (root1_domain_of_saved_cell hc) h

#print axioms saved_cell_extended_consumer
#print axioms saved_cell_extended_reduced_consumer
end N8Review.Root1ResidualJoinDec3ExtendedV2
