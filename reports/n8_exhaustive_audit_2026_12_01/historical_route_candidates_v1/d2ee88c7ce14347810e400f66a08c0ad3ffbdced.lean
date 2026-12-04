import Fresh.BandAssemblyReduced
import Fresh.M4ZoneAssembly
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The band premise in the form its consumer reads (handoff, 2026-11-23)

New file; nothing existing is edited.

`Fresh.BandNoCarve.outsideBelow17_of_bandData` uses `BandCertData` (five named schemas) only
through `clearPoint_of_bandCert`: each schema gives a `BandClearPoint`, a clear point
`s ∈ [1,7] ∪ [9,15]` of the normalised tuple, and `cascadeLandsBelow17_of_clearPoint` turns
that into the landing.  This file states the premise at that point:

* `BandClearSorted`: every sorted band tuple pinned at `g 0 = 1` has a `BandClearPoint`.
* `bandClearSorted_of_bandCertData`: `BandCertData` implies it, so nothing already paid
  toward `BandCertData` is lost by the change of premise.
* `outsideBelow17_of_bandClearSorted` and `lonelyRunnerEight_of_bandClear_tail`: the
  assembly from `BandClearSorted` and `TailBelow17`.
* `bandClearPoint_of_zone`: a `true` verdict of E925's gap-pattern zone checker with
  `w = 1` on a box gives `BandClearPoint` for every positive pinned reading vector of the
  box.  So the band can be paid by the same certificate trees as the M4 and chain boxes:
  the instant is the last gap entry `R = max_r (8 m_r + 1)/g_r` of the leaf's pattern.

The covering step (every sorted band tuple lies in a box with a `true` zone verdict) is
not supplied here; it is the remaining band obligation [PROVISIONAL: covering -- supports
`BandClearSorted`].
-/

namespace Fresh.BandZoneAssembly

open Fresh Fresh.Cascade Fresh.Certs Fresh.FilterSkeleton Fresh.FilterAssembly
open Fresh.BandNoCarve Fresh.ZoneCover Fresh.M4SplitCheck

/-- **The band premise at its consumer**: every sorted band tuple pinned at `1` has a clear
point in `[1,7] ∪ [9,15]`. [PROVISIONAL: covering] -/
-- STANDING: OWED
def BandClearSorted : Prop :=
  ∀ f : Fin 7 → ℝ, f 0 = 1 → Monotone f → (∀ i, 1 ≤ f i ∧ f i ≤ 49) → 17 < f 6 →
    BandClearPoint f

/-- The sorted form gives the clear point for a band tuple in any order. -/
theorem bandClearPoint_of_sorted (H : BandClearSorted) {g : Fin 7 → ℝ} (hg : BandRange g) :
    BandClearPoint g := by
  obtain ⟨bounds, ⟨j, hj⟩, ⟨i, hi⟩⟩ := hg
  let σ := Tuple.sort g
  let f := g ∘ σ
  have ordered : Monotone f := Tuple.monotone_sort g
  have hp : f 0 = 1 := by
    apply le_antisymm _ (bounds (σ 0)).1
    calc
      f 0 ≤ f (σ.symm i) := ordered (Fin.zero_le _)
      _ = 1 := by simpa [f] using hi
  have hf : 17 < f 6 := by
    calc
      17 < f (σ.symm j) := by simpa [f] using hj
      _ ≤ f 6 := ordered (by have := (σ.symm j).isLt; omega)
  obtain ⟨s, h1, h15, hw, hclear⟩ := H f hp ordered (fun k => bounds (σ k)) hf
  exact ⟨s, h1, h15, hw, fun k => by simpa [f] using hclear (σ.symm k)⟩

#print axioms bandClearPoint_of_sorted

/-- `BandCertData` implies the consumer-level premise. -/
theorem bandClearSorted_of_bandCertData (h : BandCertData) : BandClearSorted := by
  intro f h0 _ hb h6
  exact clearPoint_of_bandCert (h f ⟨hb, ⟨6, h6⟩, ⟨0, h0⟩⟩)

#print axioms bandClearSorted_of_bandCertData

/-- **`OutsideBelow17` from the consumer-level band premise** (the chain of
`outsideBelow17_of_bandData` with the schema step removed). -/
theorem outsideBelow17_of_bandClearSorted (H : BandClearSorted) : OutsideBelow17 := by
  intro v hv k m hm hex hmax
  obtain ⟨g, hrange, himage⟩ := bandTuple hv hm hex hmax
  obtain ⟨s, hs1, hs2, hsw, hcl⟩ := bandClearPoint_of_sorted H hrange
  exact cascadeLandsBelow17_of_clearPoint hv hm s hs1 hs2 hsw (clear_of_image himage hcl)

#print axioms outsideBelow17_of_bandClearSorted

/-- **`LonelyRunnerEight` from the band clear points and the tail.**  The M4 and chain
premises are the zone theorems of E925. -/
theorem lonelyRunnerEight_of_bandClear_tail (H : BandClearSorted) (hTail : TailBelow17) :
    LonelyRunnerEight :=
  FilterAssemblyPerBoxV2.filterAssemblyPerBoxPinned
    Fresh.M4ZoneChunks.m4BoxNoCarvePinned_proved Fresh.ChainZone.chainBoxSoundPinned_proved
    (outsideBelow17_of_bandClearSorted H) hTail

#print axioms lonelyRunnerEight_of_bandClear_tail

/-- **A zone verdict pays the band on its box**: with `w = 1` the zone checker's instant
puts reading `0 = 1` in gap `[1,7]` or `[9,15]`, which is a `BandClearPoint`. -/
theorem bandClearPoint_of_zone (t : ZT) (box : List (ℕ × ℕ))
    (h : zc 1 t (rootZ box) = true) (g : Fin 7 → ℝ) (hb : InBox 1 box g)
    (hg : ∀ i, 0 < g i) (h0 : g 0 = 1) : BandClearPoint g := by
  obtain ⟨R, hwin, hcl⟩ := Fresh.M4ZoneAssembly.zc_goodR2 t box h g hb hg h0
  rcases hwin with ⟨h1, h7⟩ | ⟨h9, h15⟩
  · exact ⟨R, h1, by linarith, Or.inl h7, hcl⟩
  · exact ⟨R, by linarith, h15, Or.inr h9, hcl⟩

#print axioms bandClearPoint_of_zone

end Fresh.BandZoneAssembly
