import GridTop54To56V6
import ComparableTailFirstMovesV1

/-! Consumer join for the continuous subject-zero grid-top slice only. -/

namespace N8Review.GridTop54To56Consumer

noncomputable section

open N8Review.GridTop54To56
open N8Review.ComparableTailFirstMoves
open Fresh

def gridTopConsumerDifferences (q : ℝ) : Fin 7 → ℝ := ![1, 3, 4, 5, 7, 18, q]

#print axioms gridTopConsumerDifferences

theorem gridTopConsumerImage (q : ℝ) :
    Finset.univ.image (gridTopConsumerDifferences q) = gridTopReadings q := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    fin_cases i
    · refine Finset.mem_image.mpr ⟨(1 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(2 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(3 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(4 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(5 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(6 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(7 : Fin 8), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    fin_cases i
    · exact ((Finset.mem_erase.mp hi).1 rfl).elim
    · refine Finset.mem_image.mpr ⟨(0 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(1 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(2 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(3 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(4 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(5 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]
    · refine Finset.mem_image.mpr ⟨(6 : Fin 7), Finset.mem_univ _, ?_⟩
      simp [gridTopOffset, gridTopConsumerDifferences]

#print axioms gridTopConsumerImage

theorem gridTopSavedBandClearPoint {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    SavedBandClearPoint (gridTopConsumerDifferences q) := by
  refine ⟨25 / 18, by norm_num, by norm_num, Or.inl (by norm_num), ?_⟩
  intro i
  have hi : gridTopConsumerDifferences q i ∈ Finset.univ.image (gridTopConsumerDifferences q) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hi' : gridTopConsumerDifferences q i ∈ gridTopReadings q := by
    rw [← gridTopConsumerImage q]
    exact hi
  have hc := gridTop_end_lonely hqlo hqhi (gridTopConsumerDifferences q i) hi'
  change (1 / 8 : ℝ) ≤ distInt (gridTopConsumerDifferences q i * ((25 / 18 : ℝ) / 8))
  rw [show (25 / 18 : ℝ) / 8 = 25 / 144 by norm_num]
  exact hc

#print axioms gridTopSavedBandClearPoint

theorem no_saved_band_clear_is_impossible {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (hno : ¬ SavedBandClearPoint (gridTopConsumerDifferences q)) : False := by
  exact hno (gridTopSavedBandClearPoint hqlo hqhi)

#print axioms no_saved_band_clear_is_impossible

end
end N8Review.GridTop54To56Consumer
