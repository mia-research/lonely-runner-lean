import Parent2529CascadeV3
import Parent2529CascadeChainsV1
import Parent2529StartV1
import Parent2529MovesV1
import Parent2529AHLandingV2
import Parent2529TerminalV1

/-! Exact finite composition for the one recorded [25,29) parent.
All phase and move claims are imported from the adjacent accepted modules;
the only hypothesis of the final theorem is the saved parent box. -/

namespace N8Review.Parent2529CascadeComposition

open Fresh Fresh.Cascade
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529CascadeChains
open N8Review.Parent2529Start
open N8Review.Parent2529Moves
open N8Review.Parent2529AHLanding
open N8Review.Parent2529Terminal

theorem parent2529_cascade_fixes {g : Fin 7 → ℝ} (hp : Parent g) :
    CascadeFixes (readings g) (1/8) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hp' : Parent g := ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  by_cases h5 : g 5 = 7
  · exact fixes_after_zero_moves (start_step_fixed hp' h5)
  · have hgt : 7 < g 5 := lt_of_le_of_ne h5l (Ne.symm h5)
    have hstart := start_step_to_E hp' hgt
    by_cases h4clear : 9*g 4 ≤ 7*g 5
    · by_cases htopE : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5
      · have hEF := parent_step_eq_of_move (R := 9/g 5) (T := 33/g 6)
          (E_move_to_F hp' h4clear htopE)
        by_cases h4Fbad : 7*g 6 < 33*g 4
        · have hFA := parent_step_eq_of_move (R := 33/g 6) (T := 9/g 4)
            (F_move_to_A hp' htopE.2 h4Fbad)
          have h36 : 36 ≤ 7*g 4 := by nlinarith
          by_cases htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4
          · rcases x4_landing_step_and_terminal hp' h36 htopA.1 htopA.2 with ⟨hAG,hGG⟩
            exact fixes_after_four_moves hstart hEF hFA hAG hGG
          · exact fixes_after_three_moves hstart hEF hFA
              (x4_landing_step_fixed hp' h36 htopA)
        · exact fixes_after_two_moves hstart hEF
            (F_step_fixed hp' htopE.2 (le_of_not_gt h4Fbad))
      · exact fixes_after_one_move hstart (E_step_fixed hp' h4clear htopE)
    · have hEA := parent_step_eq_of_move (R := 9/g 5) (T := 9/g 4)
        (E_move_to_A hp' (lt_of_not_ge h4clear))
      have h36 : 36 ≤ 7*g 4 := by nlinarith
      by_cases htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4
      · rcases x4_landing_step_and_terminal hp' h36 htopA.1 htopA.2 with ⟨hAG,hGG⟩
        exact fixes_after_three_moves hstart hEA hAG hGG
      · exact fixes_after_two_moves hstart hEA (x4_landing_step_fixed hp' h36 htopA)

#print axioms parent2529_cascade_fixes

end N8Review.Parent2529CascadeComposition
