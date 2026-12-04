import TailNativeCommensurabilityReductionV1
import TailPhysicalNormalizationV2
import Root1PhysicalTransportDec4V1

/-!
Rules: 1, 5, 6, 7, 8, 13, 15, 16, 18, 21, 22.

Physical join for the retained native commensurability reduction. The exact
integer profile concerns normalized disparities and allows ties; it makes no
claim about physical speeds. The denominator is an unrestricted positive
natural. The other branch transports a positive normalized clear time to a
positive physical isolation time. No full-tail numerical guard is used.
-/

namespace N8Review.TailNativeCommensurabilityPhysicalV1

open Fresh Fresh.Cascade

/-- Every actual arrangement and subject either has a physical isolation, or
its exact normalized disparity image is represented by one positive monotone
integer profile with an unrestricted positive denominator. -/
theorem physical_isolation_or_native_commensurability
    {v : Fin 8 → ℝ} (hv : Fresh.IsArrangement v) (k : Fin 8) :
    ∃ m : ℝ, Fresh.IsDmin v k m ∧ 0 < m ∧
      (Fresh.Isolation v k ∨
        ∃ (D : ℕ) (h : Fin 7 → ℕ),
          0 < D ∧ h 0 = D ∧ (∀ i, 0 < h i) ∧ Monotone h ∧
          (Fresh.disparitySet v k).image (fun d : ℝ => d / m) =
            Finset.univ.image (fun i : Fin 7 => (h i : ℝ) / (D : ℝ))) := by
  obtain ⟨m, hm, hmpos, g, hpin, hgmono, himage⟩ :=
    N8Review.TailPhysicalNormalizationV2.exists_normalized_representative hv k
  obtain hbranch :=
    N8Review.TailNativeCommensurabilityReductionV1.positive_clear_or_native_commensurate
      g hpin hgmono
  refine ⟨m, hm, hmpos, ?_⟩
  rcases hbranch with ⟨T, hT, hclear⟩ | ⟨D, h, hD, hzero, hpositive, hmono, hcomm⟩
  · have hnormalized :
        Fresh.Cascade.LonelyAt (N8Review.Parent2529CascadeV3.readings g) T := by
      intro d hd
      change d ∈ Finset.univ.image g at hd
      rcases Finset.mem_image.mp hd with ⟨i, -, rfl⟩
      exact hclear i
    have hphysical :=
      N8Review.Root1PhysicalTransportDec4V1.physical_lonely_of_normalized himage
        hnormalized
    have hisolated : Fresh.IsolatedAt v k (T / m) :=
      (Fresh.Cascade.isolatedAt_iff_lonelyAt v k (T / m)).mpr hphysical
    exact Or.inl ⟨T / m, div_pos hT hmpos, hisolated⟩
  · have hprofile :
        (Fresh.disparitySet v k).image (fun d : ℝ => d / m) =
          Finset.univ.image (fun i : Fin 7 => (h i : ℝ) / (D : ℝ)) := by
      rw [← himage]
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [← hcomm i]
        exact hix
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [hcomm i]
        exact hix
    exact Or.inr ⟨D, h, hD, hzero, hpositive, hmono, hprofile⟩

#print axioms physical_isolation_or_native_commensurability

end N8Review.TailNativeCommensurabilityPhysicalV1
