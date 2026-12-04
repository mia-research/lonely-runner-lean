import Mathlib
import Fresh.Framework
import Fresh.Cascade
import Fresh.Localisation

/-! Rules: 1,5,8,13,16,17,18.
Construct the standard sorted normalized-disparity tuple for one actual
physical subject. Ties are retained as repeated coordinates; only the Finset
image collapses equal values. This is a normalization join only: no tail
numerical guards, noBand, lonely witness, or full n=8 conclusion is proved.
The sort construction follows recovered GlobalTailAssembly.lean:26-49 as text;
no historical module or dispatcher is imported.
-/

noncomputable section
namespace N8Review.TailPhysicalNormalizationV2

open Fresh Fresh.Cascade Fresh.Localisation

/-- A least disparity is strictly positive in every positive injective
physical arrangement. -/
theorem dmin_pos {v : Fin 8 → ℝ} (hv : Fresh.IsArrangement v)
    {k : Fin 8} {m : ℝ} (hm : Fresh.IsDmin v k m) : 0 < m := by
  exact (Fresh.Cascade.disparitySet_pos hv k) m hm.1

#print axioms dmin_pos

/-- Every actual physical subject admits a seven-slot, nondecreasing normalized
representative with first entry 1 and exactly the normalized disparity image.
The seven slots index the seven other runners, so equal absolute disparities
remain tied coordinates even though `Finset.image` identifies repetitions. -/
theorem normalized_representative {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ}
    (hm : Fresh.IsDmin v k m) :
    ∃ g : Fin 7 → ℝ,
      g 0 = 1 ∧ Monotone g ∧
      Finset.univ.image g =
        (Fresh.disparitySet v k).image (fun d : ℝ => d / m) := by
  have hmpos : 0 < m := dmin_pos hv hm
  let r : Fin 7 → ℝ := fun i => |v (k.succAbove i) - v k| / m
  let p := Tuple.sort r
  let g : Fin 7 → ℝ := r ∘ p
  have hmono : Monotone g := Tuple.monotone_sort r
  have hraw_lower (i : Fin 7) : 1 ≤ r i := by
    have hmem : |v (k.succAbove i) - v k| ∈ Fresh.disparitySet v k :=
      Fresh.Localisation.mem_disparitySet.mpr
        ⟨k.succAbove i, Fin.succAbove_ne _ _, rfl⟩
    exact (le_div_iff₀ hmpos).2 (by simpa using hm.2 hmem)
  obtain ⟨j, hjk, hjm⟩ := Fresh.Localisation.mem_disparitySet.mp hm.1
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hjk
  have hanchor : r a = 1 := by
    simp [r, hjm, hmpos.ne']
  have hsorted_anchor : g (p.symm a) = 1 := by
    dsimp [g]
    rw [p.apply_symm_apply]
    exact hanchor
  have hpin_upper : g 0 ≤ 1 := by
    rw [← hsorted_anchor]
    exact hmono (Fin.zero_le (p.symm a))
  have hpin_lower : 1 ≤ g 0 := hraw_lower (p 0)
  have himage : Finset.univ.image g =
      (Fresh.disparitySet v k).image (fun d : ℝ => d / m) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
      change r (p i) = x at hix
      have hmem : |v (k.succAbove (p i)) - v k| ∈ Fresh.disparitySet v k :=
        Fresh.Localisation.mem_disparitySet.mpr
          ⟨k.succAbove (p i), Fin.succAbove_ne _ _, rfl⟩
      exact Finset.mem_image.mpr
        ⟨|v (k.succAbove (p i)) - v k|, hmem, hix⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, hdx⟩
      obtain ⟨l, hlk, rfl⟩ := Fresh.Localisation.mem_disparitySet.mp hd
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hlk
      refine Finset.mem_image.mpr ⟨p.symm a, Finset.mem_univ _, ?_⟩
      change r (p (p.symm a)) = x
      rw [p.apply_symm_apply]
      exact hdx
  exact ⟨g, le_antisymm hpin_upper hpin_lower, hmono, himage⟩

#print axioms normalized_representative

/-- Convenience form choosing the actual subject's d_min from the checked
nonempty-disparity theorem, then returning its normalized image representative. -/
theorem exists_normalized_representative {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) (k : Fin 8) :
    ∃ m : ℝ, Fresh.IsDmin v k m ∧ 0 < m ∧
      ∃ g : Fin 7 → ℝ,
        g 0 = 1 ∧ Monotone g ∧
        Finset.univ.image g =
          (Fresh.disparitySet v k).image (fun d : ℝ => d / m) := by
  obtain ⟨m, hm⟩ := Fresh.Cascade.exists_dmin (v := v) k
  exact ⟨m, hm, dmin_pos hv hm, normalized_representative hv hm⟩

#print axioms exists_normalized_representative

end N8Review.TailPhysicalNormalizationV2
end
