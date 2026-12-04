import Parent2529CascadeCompositionV1

/-! Extract the bounded endpoint already supplied by the paid parent tree.
All fast-core clear/fixed cases are reused, not reproved. -/
namespace N8Review.Parent2529BoundedClear
open Fresh Fresh.Cascade
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Start
open N8Review.Parent2529Phases N8Review.Parent2529Moves N8Review.Parent2529Terminal
open N8Review.Parent2529AHLanding

theorem parent_bounded_clear {g : Fin 7 → ℝ} (hp : Parent g) :
    ∃ R : ℝ, 1≤R ∧ R≤7/4 ∧ LonelyAt (readings g) (R/8) := by
  have hp' := hp
  rcases hp' with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have pos : ∀ d∈readings g, 0<d := by
    intro d hd
    obtain ⟨i,rfl⟩ := reading_index_of_mem hd
    fin_cases i
    · change 0<g 0; linarith
    · change 0<g 1; linarith
    · change 0<g 2; linarith
    · change 0<g 3; linarith
    · change 0<g 4; linarith
    · change 0<g 5; linarith
    · change 0<g 6; linarith
  have p4 : 0<g 4 := by linarith
  have p5 : 0<g 5 := by linarith
  have p6 : 0<g 6 := by linarith
  have boundsE : 1≤9/g 5 ∧ 9/g 5≤7/4 := by
    constructor
    · apply (le_div_iff₀ p5).mpr; nlinarith
    · apply (div_le_iff₀ p5).mpr; nlinarith
  have boundsF : 1≤33/g 6 ∧ 33/g 6≤7/4 := by
    constructor
    · apply (le_div_iff₀ p6).mpr; nlinarith
    · apply (div_le_iff₀ p6).mpr; nlinarith
  have boundsG : 1≤41/g 6 ∧ 41/g 6≤7/4 := by
    constructor
    · apply (le_div_iff₀ p6).mpr; nlinarith
    · apply (div_le_iff₀ p6).mpr; nlinarith
  have boundsA (h36 : 36≤7*g 4) : 1≤9/g 4 ∧ 9/g 4≤7/4 := by
    constructor
    · apply (le_div_iff₀ p4).mpr; nlinarith
    · apply (div_le_iff₀ p4).mpr; nlinarith
  have finish (R : ℝ) (hl : 1≤R) (hu : R≤7/4)
      (hfix : step (readings g) (R/8)=R/8) :
      ∃ R : ℝ, 1≤R ∧ R≤7/4 ∧ LonelyAt (readings g) (R/8) := by
    refine ⟨R,hl,hu,(isMove_self_iff pos).mp ?_⟩
    have hm := isMove_step (readings g) (R/8)
    rw [hfix] at hm
    exact hm
  have atA (h36 : 36≤7*g 4) :
      ∃ R : ℝ, 1≤R ∧ R≤7/4 ∧ LonelyAt (readings g) (R/8) := by
    by_cases htopA : 39*g 4<9*g 6 ∧ 9*g 6<41*g 4
    · obtain ⟨hAG,hGG⟩ := x4_landing_step_and_terminal hp h36 htopA.1 htopA.2
      exact finish (41/g 6) boundsG.1 boundsG.2 hGG
    · exact finish (9/g 4) (boundsA h36).1 (boundsA h36).2
        (x4_landing_step_fixed hp h36 htopA)
  by_cases h5 : g 5=7
  · exact finish 1 (by norm_num) (by norm_num) (start_step_fixed hp h5)
  · by_cases h4clear : 9*g 4≤7*g 5
    · by_cases htopE : 31*g 5<9*g 6 ∧ 9*g 6<33*g 5
      · by_cases h4Fbad : 7*g 6<33*g 4
        · exact atA (by nlinarith)
        · exact finish (33/g 6) boundsF.1 boundsF.2
            (F_step_fixed hp htopE.2 (le_of_not_gt h4Fbad))
      · exact finish (9/g 5) boundsE.1 boundsE.2 (E_step_fixed hp h4clear htopE)
    · exact atA (by nlinarith)

#print axioms parent_bounded_clear
end N8Review.Parent2529BoundedClear
