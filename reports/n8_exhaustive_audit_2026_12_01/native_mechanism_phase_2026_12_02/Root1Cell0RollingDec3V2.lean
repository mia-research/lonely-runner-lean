import Root1ResidualJoinDec3V3
import ClaudeRoot1NextDec3ReachabilityV2

/-! Rules 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.
[PROVISIONAL: covering] On the exact existing open Root1Cell0, actual
ReachesX and YEntry force the only potentially active reduced Y tail reader
at U to be clear. This discharges the accepted reduced-tail premise throughout
Cell0; it does not make a claim on any other saved cell. -/
namespace N8Review.Root1Cell0RollingDec3V2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability

/-- X5-at-X followed by the A->X route and active U forces x4 clear. -/
theorem x5_A_route_U_x4_clear {g : Fin 7 → ℝ}
    (h5 : X5Band g) (hA : 7*g 4 < 9*g 3)
    (hU : 63*g 5 < 17*g 6) : 65*g 4 ≤ 15*g 6 := by
  have h3pos : 0 < g 3 := by nlinarith [h5.1, h5.2]
  have h5pos : 0 < g 5 := by nlinarith [h5.1, h3pos]
  have h6pos : 0 < g 6 := by nlinarith [hU, h5pos]
  have h13 : 13*g 4 < 3*g 6 := by
    nlinarith [h5.1, h5.2, hU, hA, h3pos, h5pos, h6pos]
  nlinarith

/-- The A->G->X route itself places x4 below the U blocker face. -/
theorem G_route_U_x4_clear {g : Fin 7 → ℝ}
    (hG : 39*g 4 < 9*g 6) : 65*g 4 ≤ 15*g 6 := by
  nlinarith

/-- W-at-X followed by the A->X route places x4 below the U blocker face. -/
theorem W_A_route_U_x4_clear {g : Fin 7 → ℝ}
    (hW : WBand g) (hA : 7*g 4 < 9*g 3) : 65*g 4 ≤ 15*g 6 := by
  have h3pos : 0 < g 3 := by nlinarith [hW.1, hW.2]
  have h6pos : 0 < g 6 := by nlinarith [hW.1, h3pos]
  have h13 : 13*g 4 < 3*g 6 := by nlinarith [hW.1, hA, h3pos, h6pos]
  nlinarith

/-- Either actual route to X combined with W-at-X puts x4 below the U face. -/
theorem W_route_U_x4_clear {g : Fin 7 → ℝ}
    (hW : WBand g)
    (hroute : (7*g 4 < 9*g 3 ∧ g 3 < g 4) ∨
      (39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3)) :
    65*g 4 ≤ 15*g 6 := by
  rcases hroute with ⟨hA, _⟩ | ⟨hG, _, _⟩
  · exact W_A_route_U_x4_clear hW hA
  · exact G_route_U_x4_clear hG

/-- Direct X5->Y, Z->Y, or W->Y actual entry plus the actual prefix to X
forces x4 clear whenever U is active at Y. -/
theorem actual_Y_entry_U_x4_clear {g : Fin 7 → ℝ}
    (hR : ReachesX g) (hE : YEntry g)
    (hU : 63*g 5 < 17*g 6) : 65*g 4 ≤ 15*g 6 := by
  have h5pos : 7 < g 5 := hR.1
  rcases hE with ⟨h5, _⟩ | ⟨_, _, hZ⟩ | ⟨hW, _, _⟩
  · rcases hR.2.2 with hA | ⟨hG, _, _⟩
    · exact x5_A_route_U_x4_clear h5 hA.1 hU
    · exact G_route_U_x4_clear hG
  · exfalso
    have hZscaled : 945*g 6 < 3087*g 5 := by nlinarith [hZ]
    have hUscaled : 3087*g 5 < 833*g 6 := by nlinarith [hU]
    nlinarith [hZscaled, hUscaled, h5pos]
  · exact W_route_U_x4_clear hW hR.2.2

/-- The two slow-reader Y antecedents cannot occur on Cell0. -/
theorem cell0_slow_Y_returns_absent {g : Fin 7 → ℝ}
    (hc : Root1Cell0 g) :
    ¬ 7*g 5 < 17*g 1 ∧
    ¬ (17*g 1 ≤ 7*g 5 ∧ 7*g 5 < 17*g 2) := by
  rcases hc with ⟨⟨hb, _⟩, h1, h2, _⟩
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, h5, _, _, _⟩
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Cell0 discharges the accepted reduced Y-tail premise under the actual
prefix and actual selected Y-entry branch. -/
theorem cell0_reduced_YTailOKR {g : Fin 7 → ℝ}
    (hc : Root1Cell0 g) (hR : ReachesX g) (hE : YEntry g) : YTailOKR g := by
  have hslow := cell0_slow_Y_returns_absent hc
  rcases hc with ⟨⟨hb, _⟩, h1, h2, _⟩
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, h5, _, h6lo, _⟩
  unfold YTailOKR VClear1R VClear2R UClear
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exfalso
    exact hslow.1 h
  · intro h h'
    exfalso
    exact hslow.2 ⟨h, h'⟩
  · intro _ hU
    constructor
    · nlinarith [h6lo]
    · exact actual_Y_entry_U_x4_clear hR hE hU

/-- [PROVISIONAL: covering] Every point in the exact saved open Cell0 has an
actual cascade fixed point, by the accepted reduced-tail theorem and the
branchwise U-clearance derivation above. -/
theorem cell0_actual_cascade_fixes {g : Fin 7 → ℝ}
    (hc : Root1Cell0 g) : CascadeFixes (readings g) (1/8) := by
  apply rn_root1_cascade_fixes_ext_R
    (root1_domain_of_saved_cell (Or.inl hc))
  intro hR hnotclear hE
  exact cell0_reduced_YTailOKR hc hR hE

#print axioms x5_A_route_U_x4_clear
#print axioms G_route_U_x4_clear
#print axioms W_A_route_U_x4_clear
#print axioms W_route_U_x4_clear
#print axioms actual_Y_entry_U_x4_clear
#print axioms cell0_slow_Y_returns_absent
#print axioms cell0_reduced_YTailOKR
#print axioms cell0_actual_cascade_fixes
end N8Review.Root1Cell0RollingDec3V2
