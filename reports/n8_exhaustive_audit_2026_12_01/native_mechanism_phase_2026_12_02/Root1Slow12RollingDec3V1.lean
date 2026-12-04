import Root1ResidualJoinDec3V3
import Root1Cell0RollingDec3V2
import ClaudeRoot1NextDec3ReachabilityV2

/-! Rules 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] The native U-face `65*g2 ≤ 7*g6` suppresses both
slow-reader Y returns and supplies U's x2 clearance. The already accepted
actual-entry lemma supplies x4 clearance from the true X/Y prefix. This proves
a conditional Root1 subdomain result, and joins it pointwise to only saved
cells 2, 3, and 5. The complementary face is not claimed. -/
namespace N8Review.Root1Slow12RollingDec3V1

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.Root1Cell0RollingDec3V2

/-- On Root1Domain under the native x2 clearance face at U, the reduced
Y-tail is discharged using actual Y-entry for the x4 face. -/
theorem root1_reduced_YTailOKR_of_Uface {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hUface : 65*g 2 ≤ 7*g 6)
    (hR : ReachesX g) (hE : YEntry g) : YTailOKR g := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hslow1 : ¬ 7*g 5 < 17*g 1 := by
    intro h
    nlinarith [hUface, h6u, h5l, h12]
  have hslow2 : ¬ 7*g 5 < 17*g 2 := by
    intro h
    nlinarith [hUface, h6u, h5l]
  unfold YTailOKR VClear1R VClear2R UClear
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (hslow1 h).elim
  · intro _ h
    exact (hslow2 h).elim
  · intro _ hUactive
    exact ⟨hUface, actual_Y_entry_U_x4_clear hR hE hUactive⟩

/-- [PROVISIONAL: covering] Actual CascadeFixes on the Root1Domain slice
where the native U x2 clearance face holds. -/
theorem root1_cascade_fixes_of_Uface {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hUface : 65*g 2 ≤ 7*g 6) :
    CascadeFixes (readings g) (1/8) := by
  apply rn_root1_cascade_fixes_ext_R hp
  intro hR hnotclear hE
  exact root1_reduced_YTailOKR_of_Uface hp hUface hR hE

/-- [PROVISIONAL: covering] Pointwise saved-cell join for ordinal 2 under the
explicit closed native U-face. -/
theorem cell2_cascade_fixes_of_Uface {g : Fin 7 → ℝ}
    (hc : Root1Cell2 g) (hUface : 65*g 2 ≤ 7*g 6) :
    CascadeFixes (readings g) (1/8) :=
  root1_cascade_fixes_of_Uface
    (root1_domain_of_parent1_open_box hc.1.1 hc.1.2) hUface

/-- [PROVISIONAL: covering] Pointwise saved-cell join for ordinal 3 under the
explicit closed native U-face. -/
theorem cell3_cascade_fixes_of_Uface {g : Fin 7 → ℝ}
    (hc : Root1Cell3 g) (hUface : 65*g 2 ≤ 7*g 6) :
    CascadeFixes (readings g) (1/8) :=
  root1_cascade_fixes_of_Uface
    (root1_domain_of_parent1_open_box hc.1.1 hc.1.2) hUface

/-- [PROVISIONAL: covering] Pointwise saved-cell join for ordinal 5 under the
explicit closed native U-face. -/
theorem cell5_cascade_fixes_of_Uface {g : Fin 7 → ℝ}
    (hc : Root1Cell5 g) (hUface : 65*g 2 ≤ 7*g 6) :
    CascadeFixes (readings g) (1/8) :=
  root1_cascade_fixes_of_Uface
    (root1_domain_of_parent1_open_box hc.1.1 hc.1.2) hUface

#print axioms root1_reduced_YTailOKR_of_Uface
#print axioms root1_cascade_fixes_of_Uface
#print axioms cell2_cascade_fixes_of_Uface
#print axioms cell3_cascade_fixes_of_Uface
#print axioms cell5_cascade_fixes_of_Uface
end N8Review.Root1Slow12RollingDec3V1
