import Fresh.Framework

namespace Fresh.BandNoCarve

/-- The band certificates produce a clear point `s ∈ [1,15]` with
`s ≤ 7` or `9 ≤ s` (i.e. `s` in the closed window range of `W₀ ∪ W₁`), clear for every
reading — exactly `cascadeLandsBelow17_of_clearPoint`'s input shape. -/
-- STANDING: DEFINITION
def BandClearPoint (g : Fin 7 → ℝ) : Prop :=
  ∃ s : ℝ, 1 ≤ s ∧ s ≤ 15 ∧ (s ≤ 7 ∨ 9 ≤ s) ∧
    ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * (s / 8))

end Fresh.BandNoCarve
