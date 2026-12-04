import Fresh.BandAssemblyReduced
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The tail premise in clear-point form (handoff, 2026-11-23)

New file; nothing existing is edited.  `Fresh.FilterAssembly.TailBelow17` asks, for every
arrangement with a normalised reading past 49, that the cascade land below 17
(`CascadeLandsBelow17`).  A clear point `s ∈ [1,7] ∪ [9,15]` of the normalised readings is a
sufficient route to that (`cascadeLandsBelow17_of_clearPoint`, the bridge the band already
uses).  This file states the tail at that point, with no reading cap:

* `TailClearSorted`: every sorted tuple pinned at `f 0 = 1` with `f 6 > 49` has a
  `BandClearPoint`.
* `tailBelow17_of_tailClearSorted`: it gives `TailBelow17`.
* `lonelyRunnerEight_of_outside_tailClear`: `LonelyRunnerEight` from `OutsideBelow17` and
  `TailClearSorted`; the M4 and chain premises are the zone theorems of E925.  With
  `Fresh.BandZoneAssembly.outsideBelow17_of_bandClearSorted` (a worktree file not yet in the
  main build, so not imported here) the two premises become `BandClearSorted` and
  `TailClearSorted`.

This route does not use `Fresh.TailStrip49Checked` (its strip check is a `native_decide`):
the strip `[49,51]` is inside `TailClearSorted`.  Whether `TailClearSorted` holds for every
tuple is not claimed here: `CascadeLandsBelow17` may hold where no clear point in `[1,15]`
exists, so `TailClearSorted` is a sufficient premise, not a restatement of `TailBelow17`.
-/

namespace Fresh.TailClearAssembly

open Fresh Fresh.Cascade Fresh.Certs Fresh.FilterSkeleton Fresh.FilterAssembly
open Fresh.BandNoCarve

/-- **The tail in clear-point form**: every sorted tuple pinned at `1` with its last reading
past 49 has a clear point in `[1,7] ∪ [9,15]`. [PROVISIONAL: covering] -/
-- STANDING: OWED
def TailClearSorted : Prop :=
  ∀ f : Fin 7 → ℝ, f 0 = 1 → Monotone f → (∀ i, 1 ≤ f i) → 49 < f 6 → BandClearPoint f

/-- The sorted form gives the clear point for a tuple in any order. -/
theorem tailClearPoint_of_sorted (H : TailClearSorted) {g : Fin 7 → ℝ}
    (bounds : ∀ i, 1 ≤ g i) (pin : ∃ i, g i = 1) (fast : ∃ i, 49 < g i) :
    BandClearPoint g := by
  obtain ⟨i, hi⟩ := pin
  obtain ⟨j, hj⟩ := fast
  let σ := Tuple.sort g
  let f := g ∘ σ
  have ordered : Monotone f := Tuple.monotone_sort g
  have hp : f 0 = 1 := by
    apply le_antisymm _ (bounds (σ 0))
    calc
      f 0 ≤ f (σ.symm i) := ordered (Fin.zero_le _)
      _ = 1 := by simpa [f] using hi
  have hf : 49 < f 6 := by
    calc
      49 < f (σ.symm j) := by simpa [f] using hj
      _ ≤ f 6 := ordered (by have := (σ.symm j).isLt; omega)
  obtain ⟨s, h1, h15, hw, hclear⟩ := H f hp ordered (fun k => bounds (σ k)) hf
  exact ⟨s, h1, h15, hw, fun k => by simpa [f] using hclear (σ.symm k)⟩

#print axioms tailClearPoint_of_sorted

/-- **`TailBelow17` from the clear-point form of the tail.** -/
theorem tailBelow17_of_tailClearSorted (H : TailClearSorted) : TailBelow17 := by
  intro v hv k m hm fast
  let g (i : Fin 7) := |v (k.succAbove i) - v k| / m
  have hm0 : 0 < m := disparitySet_pos hv k m hm.1
  have hmem (i : Fin 7) : |v (k.succAbove i) - v k| ∈ disparitySet v k :=
    Finset.mem_image.mpr ⟨k.succAbove i, Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩, rfl⟩
  have read (d : ℝ) (hd : d ∈ disparitySet v k) : ∃ i, g i = d / m := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨i, rfl⟩
  have bounds (i : Fin 7) : 1 ≤ g i := (le_div_iff₀ hm0).2 (by simpa using hm.2 (hmem i))
  obtain ⟨i, hi⟩ := read m hm.1
  have pin : ∃ i, g i = 1 := ⟨i, hi.trans (div_self (ne_of_gt hm0))⟩
  obtain ⟨d, hd, hd49⟩ := fast
  obtain ⟨j, hj⟩ := read d hd
  have top : ∃ j, 49 < g j := ⟨j, hj.symm ▸ (lt_div_iff₀ hm0).2 hd49⟩
  obtain ⟨s, hs, hu, hw, hclear⟩ := tailClearPoint_of_sorted H bounds pin top
  apply cascadeLandsBelow17_of_clearPoint hv hm s hs hu hw
  intro d hd
  obtain ⟨i, hi⟩ := read d hd
  simpa [hi] using hclear i

#print axioms tailBelow17_of_tailClearSorted

/-- **`LonelyRunnerEight` from the band branch and the clear-point tail.** -/
theorem lonelyRunnerEight_of_outside_tailClear (hO : OutsideBelow17) (Ht : TailClearSorted) :
    LonelyRunnerEight :=
  FilterAssemblyPerBoxV2.filterAssemblyPerBoxPinned
    Fresh.M4ZoneChunks.m4BoxNoCarvePinned_proved Fresh.ChainZone.chainBoxSoundPinned_proved
    hO (tailBelow17_of_tailClearSorted Ht)

#print axioms lonelyRunnerEight_of_outside_tailClear

end Fresh.TailClearAssembly
