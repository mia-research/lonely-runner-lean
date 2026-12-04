import ComparableTailFirstMovesV1

namespace N8Review.ComparableTailApplication
open Fresh Fresh.Cascade N8Review.ComparableTailFirstMoves

/-- Direct application to the ordinary pin/order/noBand premises of each
historical comparable-tail consumer. No near-kernel or core-clear hypothesis
is needed for these first two actual handovers. -/
theorem normalized_tail_forced_two_handovers (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (ordered : Monotone g) (noBand : ¬ SavedBandClearPoint g) :
    ∃ b ∈ Finset.univ.image g, ∃ c ∈ Finset.univ.image g,
      let B := nextOpening b (1/8)
      let C := nextOpening c B
      b ≠ c ∧ InWay b (1/8) ∧ InWay c B ∧
      IsMove (Finset.univ.image g) (1/8) B ∧
      IsMove (Finset.univ.image g) B C ∧
      1/8 < B ∧ B < 9/56 ∧ B < C ∧ C < 23/56 ∧
      ¬ InWay b B ∧ ¬ InWay c C ∧
      ∃ e ∈ Finset.univ.image g, e ≠ c ∧ InWay e C := by
  apply forced_two_actual_handovers
  · intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    have h := ordered (Fin.zero_le i)
    simpa only [pin] using h
  · exact saved_noBand_supplies_first_clear_exclusion g noBand

#print axioms normalized_tail_forced_two_handovers
end N8Review.ComparableTailApplication
