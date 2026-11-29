import Mathlib
import Fresh.BandComp

/-!
# The sort bridge: every `Fin 7 → ℝ` vector is monotone after a permutation

`Fresh.BandComp`'s `hSort` slot: `∀ g, BandRange g → ∃ σ : Equiv.Perm (Fin 7),
BandSorted (g ∘ σ)`.  Construction: merge-sort the PAIRS `(g i, i)` (comparison on the
first component only).  The pairs are distinct (different `i`), so the sorted list is
`Nodup` (permutation-invariant), and `List.Nodup.getEquiv` turns it into
`Fin 7 ≃ {x // x ∈ L}` whose `i`-th value is the list's `i`-th entry — the sorted order.
Projecting the index component gives σ; bijectivity: the value component determines the
pair (every pair has the `(g k, k)` form, and `k` is its index component), so the index
projection of an injective pair map is injective and it hits every `j`'s pair.
`List.Pairwise.rel_get_of_le` on the pair list is exactly `BandSorted (g ∘ σ)` — the
equivalence's value is definitionally `L.get`, and the pair's first component is
definitionally `g` of its second.  (Holds for every vector — no `BandRange` hypothesis
needed.)
-/

namespace Fresh.SortPerm7

/-- **The sort bridge** — the `hSort` slot's content, in general form. -/
theorem exists_perm_sorted (g : Fin 7 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 7), Fresh.BandNoCarve.BandSorted (g ∘ σ) := by
  -- the first-projection order on pairs is total, transitive, reflexive
  haveI htot : Std.Total (fun a b : ℝ × Fin 7 => a.1 ≤ b.1) :=
    ⟨fun a b => le_total a.1 b.1⟩
  haveI htrans : IsTrans (ℝ × Fin 7) (fun a b : ℝ × Fin 7 => a.1 ≤ b.1) :=
    ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  haveI hrefl : Std.Refl (fun a b : ℝ × Fin 7 => a.1 ≤ b.1) := ⟨fun _ => le_rfl⟩
  -- sort the pairs `(g i, i)` by value
  set lp : List (ℝ × Fin 7) := (List.finRange 7).map (fun i => (g i, i)) with hlp
  set L : List (ℝ × Fin 7) :=
    List.mergeSort lp (fun a b : ℝ × Fin 7 => decide (a.1 ≤ b.1)) with hL
  have hpair : L.Pairwise (fun a b : ℝ × Fin 7 => a.1 ≤ b.1) :=
    List.pairwise_mergeSort' (r := fun a b : ℝ × Fin 7 => a.1 ≤ b.1) _
  have hperm : L.Perm lp := List.mergeSort_perm lp (fun a b : ℝ × Fin 7 => decide (a.1 ≤ b.1))
  have hndlp : lp.Nodup := by
    rw [hlp]
    exact List.Nodup.map (f := fun i : Fin 7 => (g i, i))
      (fun a b hab => congrArg Prod.snd hab) (List.nodup_finRange 7)
  have hmemall : ∀ i : Fin 7, (g i, i) ∈ L := fun i =>
    (List.Perm.mem_iff hperm).mpr
      (List.mem_map_of_mem (f := fun i : Fin 7 => (g i, i)) (List.mem_finRange i))
  have hndL : L.Nodup := hndlp.perm hperm.symm
  have hlen : L.length = 7 := by
    have h2 : lp.length = 7 := by simp [hlp, List.length_finRange]
    rw [hperm.length_eq]
    exact h2
  have hlt : ∀ i : Fin 7, i.val < L.length := fun i => by rw [hlen]; exact i.isLt
  -- every element of `L` has the `(g k, k)` form, so its value component determines it
  have hform : ∀ x ∈ L, x = (g x.2, x.2) := by
    intro x hx
    have hx' : x ∈ lp := (List.Perm.mem_iff hperm).mp hx
    rw [hlp] at hx'
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx'
    simp
  have hfst : ∀ p : Fin L.length, ((L.get p : ℝ × Fin 7)).1 = g ((L.get p : ℝ × Fin 7)).2 :=
    fun p => congrArg Prod.fst (hform (L.get p) (List.get_mem L p))
  -- the permutation and its two bijectivity halves
  have hinj : Function.Injective fun i => (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2 := by
    intro i j hij
    have h1 : (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7) =
        (g (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2, (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2) :=
      hform _ (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩).property
    have h2 : (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7) =
        (g (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7).2, (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7).2) :=
      hform _ (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩).property
    have hij' : (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2 = (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7).2 := hij
    have h2' : (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7) =
        (g (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2, (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2) :=
      h2.trans (congrArg (fun x => (g x, x)) hij'.symm)
    have hpos : (⟨i.val, hlt i⟩ : Fin L.length) = ⟨j.val, hlt j⟩ :=
      (List.Nodup.getEquiv L hndL).injective (Subtype.ext (h1.trans h2'.symm))
    exact Fin.ext (congrArg (fun p : Fin L.length => p.val) hpos)
  have hsurj : Function.Surjective fun i => (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2 := by
    intro j
    obtain ⟨p, hp⟩ := (List.Nodup.getEquiv L hndL).surjective (⟨(g j, j), hmemall j⟩ : {x // x ∈ L})
    refine ⟨⟨p.val, Nat.lt_of_lt_of_eq p.isLt hlen⟩, ?_⟩
    have hpe : List.Nodup.getEquiv L hndL
        ⟨(⟨p.val, Nat.lt_of_lt_of_eq p.isLt hlen⟩ : Fin 7).val, hlt _⟩ =
        ⟨(g j, j), hmemall j⟩ := hp
    show (List.Nodup.getEquiv L hndL
      ⟨(⟨p.val, Nat.lt_of_lt_of_eq p.isLt hlen⟩ : Fin 7).val, hlt _⟩ :
      ℝ × Fin 7).2 = j
    rw [hpe]
  refine ⟨Equiv.ofBijective (fun i => (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2)
    ⟨hinj, hsurj⟩, fun i j hij => ?_⟩
  have hrel := hpair.rel_get_of_le (a := ⟨i.val, hlt i⟩) (b := ⟨j.val, hlt j⟩)
    (Fin.le_iff_val_le_val.2 hij)
  show g ((List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2) ≤ g ((List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7).2)
  rw [show (List.Nodup.getEquiv L hndL ⟨i.val, hlt i⟩ : ℝ × Fin 7).2 =
      (L.get (⟨i.val, hlt i⟩ : Fin L.length) : ℝ × Fin 7).2 from
      congrArg Prod.snd (List.Nodup.getEquiv_apply_coe L hndL ⟨i.val, hlt i⟩),
    show (List.Nodup.getEquiv L hndL ⟨j.val, hlt j⟩ : ℝ × Fin 7).2 =
      (L.get (⟨j.val, hlt j⟩ : Fin L.length) : ℝ × Fin 7).2 from
      congrArg Prod.snd (List.Nodup.getEquiv_apply_coe L hndL ⟨j.val, hlt j⟩),
    ← hfst ⟨i.val, hlt i⟩, ← hfst ⟨j.val, hlt j⟩]
  exact hrel

#print axioms Fresh.SortPerm7.exists_perm_sorted

/-- **The `hSort` slot discharged**: `Fresh.BandComp.bandCertData6_of_tranches` takes
`hSort : ∀ g : Fin 7 → ℝ, BandRange g → ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ)`;
the sort bridge holds for every vector, so the `BandRange` hypothesis is ignored. -/
theorem hSort_discharged : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange g →
    ∃ σ : Equiv.Perm (Fin 7), Fresh.BandNoCarve.BandSorted (g ∘ σ) :=
  fun g _ => exists_perm_sorted g

#print axioms Fresh.SortPerm7.hSort_discharged

end Fresh.SortPerm7
