import Root1ResidualJoinDec3V3

/-! Rules 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] On the exact saved open Root1 cells 1 and 4, their
common `g4 < 41/8` face makes the actual AReached alternatives impossible.
The accepted Root1 conditional theorem therefore applies vacuously at X and
gives CascadeFixes from the saved initial time. -/
namespace N8Review.Root1LowG4RollingDec3V3

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover

/-- The exact common low-g4 face excludes both actual entries to A. -/
theorem low_g4_excludes_AReached {g : Fin 7 → ℝ}
    (h4 : g 4 < 41/8) (h5 : 7 < g 5) (h6 : 25 < g 6) :
    ¬ AReached g := by
  unfold AReached
  intro h
  rcases h with h | ⟨_, _, hF⟩
  · nlinarith
  · nlinarith

/-- On either saved cell, the actual prefix cannot reach X because it cannot
first reach A. -/
theorem no_ReachesX_of_low_g4 {g : Fin 7 → ℝ}
    (hA : ¬ AReached g) : ¬ ReachesX g := by
  intro hR
  exact hA hR.2.1

/-- [PROVISIONAL: covering] Actual CascadeFixes on the entire exact open saved
Cell1; its strict g4 upper face blocks all A entry, so the paid conditional
Root1 mechanism has a vacuous XClear premise. -/
theorem cell1_cascade_fixes {g : Fin 7 → ℝ}
    (hc : Root1Cell1 g) : CascadeFixes (readings g) (1/8) := by
  rcases hc with ⟨⟨hb, hs⟩, _, _, h4⟩
  have hp : Root1Domain g := root1_domain_of_parent1_open_box hb hs
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, h5, _, h6, _⟩
  have hA : ¬ AReached g := low_g4_excludes_AReached h4 h5 h6
  have hR : ¬ ReachesX g := no_ReachesX_of_low_g4 hA
  exact root1_cascade_fixes hp (fun h => (hR h).elim)

/-- [PROVISIONAL: covering] Actual CascadeFixes on the entire exact open saved
Cell4, by the same actual A-entry exclusion. -/
theorem cell4_cascade_fixes {g : Fin 7 → ℝ}
    (hc : Root1Cell4 g) : CascadeFixes (readings g) (1/8) := by
  rcases hc with ⟨⟨hb, hs⟩, _, _, h4⟩
  have hp : Root1Domain g := root1_domain_of_parent1_open_box hb hs
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, h5, _, h6, _⟩
  have hA : ¬ AReached g := low_g4_excludes_AReached h4 h5 h6
  have hR : ¬ ReachesX g := no_ReachesX_of_low_g4 hA
  exact root1_cascade_fixes hp (fun h => (hR h).elim)

#print axioms low_g4_excludes_AReached
#print axioms no_ReachesX_of_low_g4
#print axioms cell1_cascade_fixes
#print axioms cell4_cascade_fixes
end N8Review.Root1LowG4RollingDec3V3
