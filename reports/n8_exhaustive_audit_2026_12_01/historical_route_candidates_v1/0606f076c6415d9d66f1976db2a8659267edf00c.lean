import Fresh.CascadeEndpoint
import Fresh.FilterAssembly

namespace Fresh.FilterAssembly

open Fresh.Cascade Set

/-- A single two-window coverage theorem up to a uniform cap can replace
all bounded obligations of the assembly. -/
def BoundedWindowCoverage (B : ℝ) : Prop :=
  ∀ ds : Finset ℝ, ds.card ≤ 7 → 1 ∈ ds →
    (∀ d ∈ ds, 1 ≤ d ∧ d ≤ B) →
    ∃ t ∈ Icc (1/8:ℝ) (7/8) ∪ Icc (9/8) (15/8), LonelyAt ds t

/-- It suffices to certify a candidate at the start or at a runner opening
in either window. This is also necessary for bounded window coverage. -/
theorem boundedWindowCoverage_iff_openings {B : ℝ} :
    BoundedWindowCoverage B ↔
      ∀ ds : Finset ℝ, ds.card ≤ 7 → 1 ∈ ds →
        (∀ d ∈ ds, 1 ≤ d ∧ d ≤ B) →
        (∃ t ∈ insert (1/8:ℝ) (openingsUpTo ds (7/8)),
          t ∈ Icc (1/8:ℝ) (7/8) ∧ LonelyAt ds t) ∨
        (∃ t ∈ insert (9/8:ℝ) (openingsUpTo ds (15/8)),
          t ∈ Icc (9/8:ℝ) (15/8) ∧ LonelyAt ds t) := by
  classical
  constructor
  · intro cover ds hcard hone hbounds
    have hp (d : ℝ) (hd : d ∈ ds) := zero_lt_one.trans_le (hbounds d hd).1
    obtain ⟨t, ht, hc⟩ := cover ds hcard hone hbounds
    rcases ht with ht | ht
    · exact Or.inl ((clear_in_Icc_iff_opening hp (by norm_num)).mp ⟨t, ht, hc⟩)
    · exact Or.inr ((clear_in_Icc_iff_opening hp (by norm_num)).mp ⟨t, ht, hc⟩)
  · intro cover ds hcard hone hbounds
    rcases cover ds hcard hone hbounds with ⟨t, _, ht, hc⟩ | ⟨t, _, ht, hc⟩
    · exact ⟨t, Or.inl ht, hc⟩
    · exact ⟨t, Or.inr ht, hc⟩

theorem allLandBelow17_of_boundedWindowCoverage {B : ℝ}
    (cover : BoundedWindowCoverage B)
    (tail : ∀ v : Fin 8 → ℝ, Fresh.IsArrangement v →
      ∀ (k : Fin 8) (m : ℝ), Fresh.IsDmin v k m →
      (∃ d ∈ disparitySet v k, B * m < d) →
      Fresh.FilterSkeleton.CascadeLandsBelow17 (disparitySet v k) m) :
    Fresh.FilterSkeleton.AllArrangementsLandBelow17 := by
  intro v hv k m hm
  by_cases hmax : ∀ d ∈ disparitySet v k, d ≤ B * m
  · let ds := (disparitySet v k).image (fun d => d / m)
    have hm0 : 0 < m := disparitySet_pos hv k m hm.1
    have hcard : ds.card ≤ 7 := by
      have hc : (disparitySet v k).card ≤ 7 := by
        unfold disparitySet
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
        decide
      exact Finset.card_image_le.trans hc
    have hone : 1 ∈ ds := Finset.mem_image.mpr ⟨m, hm.1, div_self hm0.ne'⟩
    have hbounds (x : ℝ) (hx : x ∈ ds) : 1 ≤ x ∧ x ≤ B := by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(le_div_iff₀ hm0).mpr (by simpa using hm.2 hd),
        (div_le_iff₀ hm0).mpr (hmax d hd)⟩
    obtain ⟨t, ht, hclear⟩ := cover ds hcard hone hbounds
    have hnorm (d : ℝ) (hd : d ∈ disparitySet v k) :
        (1/8:ℝ) ≤ distInt ((d/m) * (8*t/8)) := by
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using
        hclear (d/m) (Finset.mem_image_of_mem _ hd)
    rcases ht with h | h
    · exact cascadeLandsBelow17_of_clearPoint hv hm (8*t) (by linarith [h.1])
        (by linarith [h.2]) (Or.inl (by linarith [h.2])) hnorm
    · exact cascadeLandsBelow17_of_clearPoint hv hm (8*t) (by linarith [h.1])
        (by linarith [h.2]) (Or.inr (by linarith [h.1])) hnorm
  · push Not at hmax
    exact tail v hv k m hm hmax

theorem lonelyRunnerEight_of_windowCoverage49 (cover : BoundedWindowCoverage 49)
    (tail : TailBelow17) : Fresh.LonelyRunnerEight :=
  Fresh.FilterSkeleton.lonelyRunnerEight_of_allLandBelow17
    (allLandBelow17_of_boundedWindowCoverage cover tail)

#print axioms boundedWindowCoverage_iff_openings
#print axioms allLandBelow17_of_boundedWindowCoverage
#print axioms lonelyRunnerEight_of_windowCoverage49

end Fresh.FilterAssembly
