import Mathlib
import Fresh.BandComp

/-!
# The sort bridge: every `Fin 7 → ℝ` vector is monotone after a permutation

`Fresh.BandComp`'s `hSort` slot: `∀ g, BandRange g → ∃ σ : Equiv.Perm (Fin 7),
BandSorted (g ∘ σ)`.  Construction: merge-sort the PAIRS `(g i, i)` (comparison on the
first component only).  The pairs are distinct (different `i`), so the sorted list is
`Nodup` (permutation-invariant), and `List.Nodup.getEquiv` turns it into
`Fin 7 ≃ {x // x ∈ L}` whose `i`-th value is the list's `i`-th entry — the sorted
order.  Projecting the index component gives a bijection `σ` (pairs distinct + every
pair present), i.e. an `Equiv.Perm (Fin 7)`, and `List.Pairwise.rel_get_of_le` on the
pair list is exactly `BandSorted (g ∘ σ)`.  (Holds for every vector — no `BandRange`
hypothesis needed.)
-/

namespace Fresh.SortPerm7

/-- **The sort bridge** — the `hSort` slot's content, in general form. -/
theorem exists_perm_sorted (g : Fin 7 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 7), Fresh.BandNoCarve.BandSorted (g ∘ σ) := by
  set lp : List (ℝ × Fin 7) := (List.finRange 7).map (fun i => (g i, i)) with hlp
  set L : List (ℝ × Fin 7) :=
    List.mergeSort lp (fun a b : ℝ × Fin 7 => decide (a.1 ≤ b.1)) with hL
  have hpair : L.Pairwise (fun a b : ℝ × Fin 7 => a.1 ≤ b.1) :=
    List.pairwise_mergeSort' (r := fun a b : ℝ × Fin 7 => a.1 ≤ b.1) _
  have hperm : L.Perm lp := List.mergeSort_perm lp (fun a b : ℝ × Fin 7 => decide (a.1 ≤ b.1))
  have hnd : lp.Nodup := by
    rw [hlp]
    exact List.nodup_map_of_nodup (f := fun i : Fin 7 => (g i, i))
      (List.finRange_nodup 7) (fun a b hab => Fin.ext (congrArg Prod.snd hab))
  have hmemall : ∀ i : Fin 7, (g i, i) ∈ L := fun i =>
    List.Perm.mem_iff hperm |>.mpr
      (List.mem_map_of_mem (f := fun i : Fin 7 => (g i, i)) (List.mem_finRange i))
  have hndL : L.Nodup := hnd.perm hperm.symm
  have hlen : L.length = 7 := by
    have h2 : lp.length = 7 := by simp [hlp, List.finRange_length]
    rw [hperm.length_eq]
    exact h2
  have hE := List.Nodup.getEquiv L hndL
  -- the get-form of the equivalence (definitional)
  have hEget : ∀ i : Fin 7, ((hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ :
      Fin L.length) : ℝ × Fin 7)) = L.get ⟨i.val, by rw [hlen]; exact i.isLt⟩ := fun _ =>
    by simp [List.Nodup.getEquiv]
  refine ⟨Equiv.ofBijective (fun i : Fin 7 => (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ :
      Fin L.length) : ℝ × Fin 7).2) ?_, ?_⟩
  · constructor
    · -- injective: distinct list positions carry distinct pairs
      intro i j hij
      apply hndL.get_inj_iff.1
      have : (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) : ℝ × Fin 7) =
          (hE (⟨j.val, by rw [hlen]; exact j.isLt⟩ : Fin L.length) : ℝ × Fin 7) := by
        rw [show (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) = hE.symm
          (⟨(fun i : Fin 7 => (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) :
            ℝ × Fin 7).2) i, by rw [hlen]; exact i.isLt⟩ : {x // x ∈ L}) from rfl,
          show (⟨j.val, by rw [hlen]; exact j.isLt⟩ : Fin L.length) = hE.symm
          (⟨(fun i : Fin 7 => (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) :
            ℝ × Fin 7).2) j, by rw [hlen]; exact j.isLt⟩ : {x // x ∈ L}) from rfl,
          show hE.symm _ = hE.symm _ from by rw [hij]]
      rw [hEget, hEget] at this
      exact this
    · -- surjective: every j's pair is in L, hence hit by the equivalence
      intro j
      have hpL : (g j, j) ∈ L := hmemall j
      obtain ⟨i, hi⟩ := hE.surjective' ⟨(g j, j), hpL⟩
      refine ⟨i.val, ?_⟩
      have hfix : (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) = i := by
        simpa [hlen] using hi.1.isLt
      rw [hfix] at hi
      rw [show (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) = i from hfix.symm]
      exact rfl
  · -- BandSorted: the equivalence visits L in sorted order
    intro i j hij
    have hget := List.Pairwise.rel_get_of_le
      (R := fun a b : ℝ × Fin 7 => a.1 ≤ b.1) hpair
      (i := ⟨i.val, by rw [hlen]; exact i.isLt⟩)
      (j := ⟨j.val, by rw [hlen]; exact j.isLt⟩)
      (by simpa using hij)
    rw [show (g ∘ fun i : Fin 7 => (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ :
      Fin L.length) : ℝ × Fin 7).2) i = (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ :
      Fin L.length) : ℝ × Fin 7).1 from rfl,
      show (g ∘ fun i : Fin 7 => (hE (⟨j.val, by rw [hlen]; exact j.isLt⟩ :
      Fin L.length) : ℝ × Fin 7).2) j = (hE (⟨j.val, by rw [hlen]; exact j.isLt⟩ :
      Fin L.length) : ℝ × Fin 7).1 from rfl,
      show (hE (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin L.length) : ℝ × Fin 7)
        = L.get ⟨i.val, by rw [hlen]; exact i.isLt⟩ from rfl,
      show (hE (⟨j.val, by rw [hlen]; exact j.isLt⟩ : Fin L.length) : ℝ × Fin 7)
        = L.get ⟨j.val, by rw [hlen]; exact j.isLt⟩ from rfl]
    exact hget

#print axioms Fresh.SortPerm7.exists_perm_sorted

end Fresh.SortPerm7
