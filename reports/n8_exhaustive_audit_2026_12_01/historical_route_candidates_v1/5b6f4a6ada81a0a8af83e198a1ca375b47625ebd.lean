import Fresh.ChainBoxChecked
import Fresh.BandNoCarve
import Fresh.TailStrip49Checked

namespace Fresh.ChainBoxReplay

open Fresh Fresh.FilterAssembly

set_option maxHeartbeats 0 in
theorem bandRootsChecked : checkRoots 49 42 = true := by
  rw [← checkRootsParallel_eq]
  native_decide

/-- The bounded band is discharged if the same cover checks through 49. -/
theorem outsideBelow17_of_checked_cap49 {depth : ℕ} (replay : checkRoots 49 depth = true) :
    OutsideBelow17 := by
  intro v hv j m hm hex hmax
  obtain ⟨g,hg,himage⟩ := Fresh.BandNoCarve.bandTuple hv hm hex hmax
  let σ := Tuple.sort g
  let f := g ∘ σ
  have ordered : Monotone f := Tuple.monotone_sort g
  obtain ⟨i,hi⟩ := hg.2.2
  have pin : f 0 = 1 := by
    apply le_antisymm _ (hg.1 (σ 0)).1
    calc
      f 0 ≤ f (σ.symm i) := ordered (Fin.zero_le _)
      _ = 1 := by simpa [f] using hi
  obtain ⟨R,hL,hU,hW,clear⟩ :=
    clearPoint_of_checked_cap (by decide) replay f pin ordered (fun i => hg.1 (σ i))
  apply cascadeLandsBelow17_of_clearPoint hv hm R hL hU hW
  apply clear_of_image himage
  intro i
  simpa [f] using clear (σ.symm i)

/-- Full bounded-band coverage, with the tail as the remaining input. -/
theorem filterAssembly_of_tail (tail : TailBelow17) : LonelyRunnerEight :=
  filterAssembly_of_band_and_tail (outsideBelow17_of_checked_cap49 bandRootsChecked) tail

#print axioms filterAssembly_of_tail

#print axioms outsideBelow17_of_checked_cap49


/-- Only rates above 51 require a tail proof after the checked strip. -/
theorem filterAssembly_of_tail_above51
    (tail : ∀ v : Fin 8 → ℝ, IsArrangement v → ∀ (j : Fin 8) (m : ℝ), IsDmin v j m →
      (∃ d ∈ disparitySet v j, 51*m < d) →
        FilterSkeleton.CascadeLandsBelow17 (disparitySet v j) m) :
    LonelyRunnerEight := by
  apply filterAssembly_of_tail
  intro v hv j m hm hex
  by_cases hcap : ∀ d ∈ disparitySet v j, d ≤ 51*m
  · let g (i : Fin 7) := |v (j.succAbove i)-v j|/m
    have himage : Finset.image g Finset.univ =
        Finset.image (fun d => d/m) (disparitySet v j) := by
      ext d
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
          ⟨Fin.succAbove_ne _ _,Finset.mem_univ _⟩),rfl⟩
      · rintro ⟨e,he,rfl⟩
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
        exact ⟨i,rfl⟩
    have hm0 := Cascade.disparitySet_pos hv j m hm.1
    have hmem (i : Fin 7) : |v (j.succAbove i)-v j| ∈ disparitySet v j :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨Fin.succAbove_ne _ _,Finset.mem_univ _⟩)
    have bounds (i : Fin 7) : 1 ≤ g i ∧ g i ≤ 51 :=
      ⟨(le_div_iff₀ hm0).mpr (by simpa using hm.2 (hmem i)),
        (div_le_iff₀ hm0).mpr (hcap _ (hmem i))⟩
    have fast : ∃ i, 49 ≤ g i := by
      obtain ⟨d,hd,hr⟩ := hex
      have h : d/m ∈ Finset.image g Finset.univ := by
        rw [himage]
        exact Finset.mem_image_of_mem _ hd
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨i,hi ▸ (le_div_iff₀ hm0).mpr hr.le⟩
    obtain ⟨R,hL,hU,hW,clear⟩ := TailStrip49.tailStrip49_clearPoint g bounds
      (FilterAssemblyPerBoxV2.pin_of_cover hv hm himage) fast
    exact cascadeLandsBelow17_of_clearPoint hv hm R hL hU hW (clear_of_image himage clear)
  · push Not at hcap
    exact tail v hv j m hm hcap

#print axioms filterAssembly_of_tail_above51

end Fresh.ChainBoxReplay
