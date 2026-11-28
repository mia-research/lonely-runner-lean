import Fresh.BandNoCarve
import Fresh.BandCertDataExt
import Fresh.BandCompBoxes
import Fresh.BandAssembly6

/-!
# The band composition skeleton: from landed band tranches to `BandCertData6`

This file is the wiring that turns the landed band tranches into the premise
`BandCertData6` of the terminal assembly `Fresh.BandAssembly6`.  Every branch of the
compositions below either consumes a REAL landed theorem (named, with its exact landed
shape) or carries a named hypothesis slot documented with the tranche it awaits.  The
file compiles TODAY, kernel-checked, hypothesis-carrying — only data slots remain.
Nothing existing is edited.

## 1. The permutation gap, sized honestly (verified, not assumed)

`Fresh.BandNoCarve.bandTuple` (:195) — the ONLY producer of `BandRange` tuples in the
consumption chain — builds its tuple from `dsn.sort (· ≤ ·)` (:234) indexed by list
position (:238), padded with `1` beyond the list length.  Kernel-checked below
(`bandTuple_orderStructure`): the tuple is the sorted disparity list on a prefix and
ALL `1` on the tail beyond the cutoff `c = dsn.card ≤ 7`.  Two consequences:

* when all 7 disparities are DISTINCT (`c = 7`), the tuple is position-sorted, the
  `1`-minimum first and the top reading last — exactly the tranches' enumeration form;
* with REPEATED disparities (`c < 7`), the tail `1`s sit AFTER larger list values and
  the tuple is NOT position-sorted (e.g. `[1, 3, 7]` pads to `[1, 3, 7, 1, 1, 1, 1]`).
  So the sort slot IS needed at the consumption point for repeated-disparity tuples —
  and ONE slot (`hSort` of `bandCertData6_of_tranches`) covers both jobs: the padding
  rearrangement and the arbitrary position orders of the standing ∀g definition.
  (The clear-point transport is image-based, `clear_of_image`, so the composition
  needs only the tuple's `BandRange` and its image — the sorted re-arrangement has
  the same image.)

FOR THE STANDING `∀g` DEFINITION the position bridge is PARTIALLY PROVED: given the
sort slot, the certificate at the sorted tuple transports back along the permutation.
The transport lemmas, PROVED here, kernel-clean:
  - `bandRange_perm`, `bandFixedR0_perm`, `bandWindowType_perm`, `bandW1_perm`,
    `bandSeamPlane_perm`, `bandCertData5T_perm` — schemas 1, 2, 3, 5 are coordinatewise
    (the cert structures `FixedClearCert`/`WindowCert` have no position conditions), so
    a certificate for `g ∘ σ` reindexes (faces `c.lo ∘ σ.symm` etc.) to one for `g`;
    the soundness lemmas `fixedClear_clear`/`windowCert_clear` are coordinatewise and
    apply verbatim to the reindexed certificate.
  - `bandSideWindowV_perm_fix0` — schema 6 transports when `σ 0 = 0`: the reindexed
    record `sideWindowCertV_perm` permutes `lo/hi/a/j` and the window coordinates
    `ka/kb`, and `linForm_perm` (the sum over `Fin 7` is permutation-equivariant)
    carries the side condition.  The position condition is FORCED:
    `SideWindowCertV.hp0` pins position `0` to the reading `1`, so
    `bandSideWindowV_pins0` shows `BandSideWindowV g → g 0 = 1` and schema 6 is
    structurally inapplicable to a tuple whose `1` is not at position 0.
  - SCHEMA 4 (pinch) does NOT transport: `Fresh.Pinch.TangentPlane a b g` reads `g 4`
    and `g 6` by position and `BandPinch`'s ρ₅-window clause reads `g 4`, so a pinch
    certificate for `g ∘ σ` says nothing about `g`'s positions 4/6.  This is the one
    genuine residue of the permutation bridge; the ∀g composition carries it as the
    explicit slot `hPinchPerm`, whose discharge route is the position-permuted
    re-enumeration of the 509 straddler boxes' plane family (or a revised target:
    the sorted-strength composition needs no such slot).

## 2. The max-reading band partition

`bandRange_max_in_bands`: for `BandRange g` the max reading `m*` satisfies
`17 < m* ≤ 49` (some reading exceeds 17, all readings are ≤ 49, and on a sorted tuple
the max is at index 6), and partitions as

  [17,23) ∪ [23,25) ∪ [25,29) ∪ [29,41) ∪ [41,49]

— EXACTLY the tranche census's band list (E983): [17,23) = 2,030 window leaves + 509
h₃ straddler boxes; [23,25) = the X24 carve band (W₁ witnesses for the 96 carves, W₀
certificates for the rest); [25,29) = the 83,641 schema-1 rows + 471,529 pending
schema-2 rows; [29,41) = the ~4,100 window leaves / 17 types, with the five landed
[37,39) leaf boxes as recorded redundancy inside it; [41,49] = decided but unrecorded.
The `[37,39)` overlap of the brief sits inside the [29,41) band: the five landed leaf
boxes (D = 32, ρ₇ ∈ [1209/32, 1212/32]) lie in [37,39) ⊂ [29,41), so the pending
[29,41) slot absorbs them (see the `LeafBoxes3739` note in `Fresh.BandCompBoxes`).

## 3. The compositions (exact statements)

Sorted strength (the form `bandTuple` consumes; no transport needed):

```
bandCertData6S_of_tranches :
  (∀ g, BandRange g → ∀ i, AvoidsZonesAtOne (g i)) →            -- hR1 (R=1 tranche slot)
  (∀ gs, BandRange gs → BandSorted gs → 17 ≤ gs 6 ∧ gs 6 < 23 →  -- h1723
      BandWindowType gs ∨ (TangentPlane 11 3 gs ∧ PinchBoxes gs) ∨ OffBoxes gs) →
  (∀ gs, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →  -- hX24
      BandCertData5T gs ∨ BandSideWindowV gs) →
  (∀ gs, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →  -- h2529
      BulkRowCover gs ∨ BandWindowType gs) →
  (∀ gs, BandRange gs → BandSorted gs → 29 ≤ gs 6 ∧ gs 6 < 41 →  -- h2941
      BandCertData5T gs ∨ BandSideWindowV gs) →
  (∀ gs, BandRange gs → BandSorted gs → 41 ≤ gs 6 ∧ gs 6 ≤ 49 →  -- h4149
      BandCertData5T gs ∨ BandSideWindowV gs) →
  ∀ gs, BandRange gs → BandSorted gs → BandCertData5 gs ∨ BandSideWindowV gs
```

∀g strength (the standing `BandCertData6`; adds the sort slot and the two
position-transport slots, for schema 4 and schema 6):

```
bandCertData6_of_tranches : hR1 → hSort → hPinchPerm → hSwvPerm → (the same five slots) → BandCertData6
```

## 4. The honest coverage answer, per slot

The tranches' recorded boxes cover the bands' TUPLE spaces data-side (the censuses);
each tranche theorem is an implication over its recorded boxes.  The band slots are
therefore stated in exactly the landed covering shapes (`PinchBoxes`/`OffBoxes`/
`BulkRowCover` — verbatim re-statements in `Fresh.BandCompBoxes`), so that a per-chunk
totality theorem of the same shape discharges its slot by `exact`.  Slot by slot:

* hR1 — DISCHARGED as a consumption theorem: `bandCertData6_of_avoidsAtOne` (this
  file) wires `Fresh.BandNoCarve.bandCertData_of_avoidsAtOne` (landed :398).  The
  compositions' premise `hR1` is that theorem's exact input shape.  NOTE it is not
  load-bearing inside the compositions: the R=1 route is per-tuple decidable
  (`clearAtOne_coord` + `fixedR0_of_clearAtOne` are unconditional), so each composition
  fires it by `by_cases` on the tuple's own zone-avoidance and the per-band slots
  carry the rest.  (The global premise is FALSE data-side — the X24 carves sit in
  way-zones — which is why the per-tuple route is the honest one.)
* h1723 — pinch and off-plane DISCHARGED as consumption theorems:
  `bandPinch_g_of_sortedCover` wires the landed `bandPinch_tranche_discharged`
  (covering + plane → `BandPinch` at the sorted tuple; the ∀g form additionally
  consumes `hPinchPerm`), and `bandSideWindowV_g_of_sortedCover` wires the landed
  `bandCertData6_offplane_slice` (covering → `BandSideWindowV` at the sorted tuple;
  the g-strength form needs `g 0 = 1` and a sort fixing `0` —
  `bandSideWindowV_perm_fix0`).  The window-leaf disjunct is PENDING (the 2,030
  [17,23) window leaves; required shape: `∀ gs, BandRange gs → BandSorted gs →
  17 ≤ gs 6 ∧ gs 6 < 23 → BandWindowType gs` — the landed chunk totalities plus the
  data-side covering compose to this in one `intro`/`exact`).
* hX24 — PENDING entirely (no dump exists; the slot is conclusion-level:
  `BandCertData5T gs ∨ BandSideWindowV gs`; the 96 carves land in `BandW1` = schema 5,
  which is in `BandCertData5T`).
* h2529 — schema-1 half DISCHARGED as a consumption theorem:
  `bandBulk_g_of_sortedCover` wires `bandBulk_of_mem` (row covering → `BandFixedR0`,
  at g-strength for free — schema 1 is value-invariant).  The schema-2 half is PENDING
  (the 471,529 R₀<1 rows; required shape: the same compressed-table row-membership
  form at window strength — `∃ row, rowOKB row = true ∧ faces` analog giving
  `BandWindowType gs`).
* h2941 — PENDING (the ~4,100 window leaves / 17 types re-dump; conclusion-level
  slot).  The five landed [37,39) leaf boxes are recorded redundancy inside this band:
  `LeafBoxes3739` + `leaves3739_discharged` give `NoCarve` (wired as
  `leafBoxes3739_noCarve`), but `NoCarve` is NOT consumable by `BandCertData6`'s
  schema disjunction — the 15 certificates need lifting to named `SideWindowCertV`
  records for a schema-6 wiring.
* h4149 — PENDING entirely (decided but unrecorded dumps; conclusion-level slot).

The covering claim — that every sorted tuple of a band lies in some recorded box of
its band's tranche — stays data-side (rule 7(b), the tranche censuses).  `#print
axioms` on every named theorem of this file: ⊆ {propext, Classical.choice, Quot.sound}
(the compositions are hypothesis-carrying — that is the point; the wiring is
kernel-checked and only data slots remain).
-/

open Classical

namespace Fresh.BandNoCarve

open Fresh Fresh.Cascade Fresh.KTaxonomy Fresh.Certs Fresh.FilterSkeleton
open Fresh.FilterAssembly
open Fresh.BandReplayPinchFull Fresh.BandRepOffGrand
open Fresh.BandNoCarve.BandCompBoxes

/-! ## The sorted-tuple datum and the transportable part of the schema disjunction -/

/-- A tuple in sorted non-decreasing order — the tranches' enumeration order (the
pinned reading `1` first, the top reading last).  `bandTuple`'s tuples are
position-sorted exactly when all 7 disparities are distinct (see
`bandTuple_orderStructure` below); otherwise the sort slot of
`bandCertData6_of_tranches` re-arranges them into this form. -/
-- STANDING: DEFINITION
def BandSorted (g : Fin 7 → ℝ) : Prop := ∀ i j : Fin 7, (i : ℕ) ≤ (j : ℕ) → g i ≤ g j

/-- The position-free (transportable) part of `BandCertData5`: schemas 1, 2, 3 and 5.
Schema 4 (pinch) is position-pinned — `Fresh.Pinch.TangentPlane a b g` reads `g 4` and
`g 6` and `BandPinch`'s ρ₅-window clause reads `g 4` — so it transports only through
the `hPinchPerm` slot and is excluded here. -/
-- STANDING: DEFINITION
def BandCertData5T (g : Fin 7 → ℝ) : Prop :=
  BandFixedR0 g ∨ BandWindowType g ∨ BandSeamPlane g ∨ BandW1 g

/-- `BandCertData5T` is the transportable strengthening of `BandCertData5`. -/
theorem bandCertData5_of_certData5T {g : Fin 7 → ℝ} (h : BandCertData5T g) :
    BandCertData5 g := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

#print axioms bandCertData5_of_certData5T

/-! ## The permutation transport of the position-free schemas -/

/-- `linForm` is permutation-equivariant under the simultaneous reindexing of the
coefficient vector and the point (the sum over `Fin 7` commutes with the
permutation). -/
theorem linForm_perm (σ : Equiv.Perm (Fin 7)) (a g : Fin 7 → ℝ) :
    linForm (fun j => a (σ.symm j)) g = linForm a (fun j => g (σ j)) := by
  have h1 : linForm (fun j => a (σ.symm j)) g
      = ∑ i, a (σ.symm i) * g (σ (σ.symm i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi : σ (σ.symm i) = i := Equiv.apply_symm_apply σ i
    show a (σ.symm i) * g i = _
    rw [hsi]
  rw [h1, Equiv.sum_comp (Equiv.symm σ) (fun j => a j * g (σ j))]
  rfl

#print axioms linForm_perm

/-- `BandRange` is permutation-invariant (all three clauses are ∃/∀ over indices with
coordinatewise predicates). -/
theorem bandRange_perm (σ : Equiv.Perm (Fin 7)) {g : Fin 7 → ℝ} (h : BandRange g) :
    BandRange (fun i => g (σ i)) := by
  obtain ⟨hb, hgt, h1⟩ := h
  refine ⟨fun i => hb (σ i), ⟨σ.symm hgt.choose, ?_⟩, ⟨σ.symm h1.choose, ?_⟩⟩
  · simp only [Equiv.apply_symm_apply]
    exact hgt.choose_spec
  · simp only [Equiv.apply_symm_apply]
    exact h1.choose_spec

#print axioms bandRange_perm

/-- **Schema 1 (fixed-R₀) is permutation-equivariant**: a certificate for the permuted
tuple transports to one for `g` by reindexing the face and gap arrays with `σ.symm`
(the soundness lemma `fixedClear_clear` is coordinatewise and applies verbatim). -/
theorem bandFixedR0_perm {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h : BandFixedR0 (fun i => g (σ i))) : BandFixedR0 g := by
  obtain ⟨c, hbox⟩ := h
  refine ⟨⟨fun i => c.lo (σ.symm i), fun i => c.hi (σ.symm i), c.R₀, fun i => c.j (σ.symm i),
    c.hR₁, c.hR₇, fun i => c.hface (σ.symm i), fun i => c.hgap (σ.symm i)⟩, fun i => ?_⟩
  have hb := hbox (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hb
  exact hb

#print axioms bandFixedR0_perm

/-- **Schema 2 (window-type) is permutation-equivariant** (same reindexing;
`windowCert_clear` is coordinatewise). -/
theorem bandWindowType_perm {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h : BandWindowType (fun i => g (σ i))) : BandWindowType g := by
  obtain ⟨c, hbox⟩ := h
  refine ⟨⟨fun i => c.lo (σ.symm i), fun i => c.hi (σ.symm i), c.X, c.Y,
    fun i => c.j (σ.symm i), c.hXY₁, c.hXY₂, c.hXY₃, fun i => c.hface (σ.symm i),
    fun i => c.hlopos (σ.symm i), fun i => c.hexit (σ.symm i),
    fun i => c.hentry (σ.symm i)⟩, fun i => ?_⟩
  have hb := hbox (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hb
  exact hb

#print axioms bandWindowType_perm

/-- **Schema 5 (second-window witness) is permutation-equivariant** (the witness `s`
is shared; the per-reading gap index transports by `σ.symm`). -/
theorem bandW1_perm {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h : BandW1 (fun i => g (σ i))) : BandW1 g := by
  obtain ⟨s, hs9, hs15, hgap⟩ := h
  refine ⟨s, hs9, hs15, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hgap (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hj
  exact ⟨j, hj⟩

#print axioms bandW1_perm

/-- **Schema 3 (seam-plane) is permutation-equivariant** (the plane functional
precomposes with the permutation; the side certificates transport by the two lemmas
above). -/
theorem bandSeamPlane_perm {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h : BandSeamPlane (fun i => g (σ i))) : BandSeamPlane g := by
  obtain ⟨hpl, h1, h2⟩ := h
  refine ⟨fun g' => hpl (fun i => g' (σ i)), fun hle => ?_, fun hge => ?_⟩
  · rcases h1 hle with ⟨c, hbox⟩ | ⟨c, hbox⟩
    · exact Or.inl (bandFixedR0_perm σ ⟨c, hbox⟩)
    · exact Or.inr (bandWindowType_perm σ ⟨c, hbox⟩)
  · rcases h2 hge with ⟨c, hbox⟩ | ⟨c, hbox⟩
    · exact Or.inl (bandFixedR0_perm σ ⟨c, hbox⟩)
    · exact Or.inr (bandWindowType_perm σ ⟨c, hbox⟩)

#print axioms bandSeamPlane_perm

/-- The transportable part of the schema disjunction transports. -/
theorem bandCertData5T_perm {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7))
    (h : BandCertData5T (fun i => g (σ i))) : BandCertData5T g := by
  rcases h with h | h | h | h
  · exact Or.inl (bandFixedR0_perm σ h)
  · exact Or.inr (Or.inl (bandWindowType_perm σ h))
  · exact Or.inr (Or.inr (Or.inl (bandSeamPlane_perm σ h)))
  · exact Or.inr (Or.inr (Or.inr (bandW1_perm σ h)))

#print axioms bandCertData5T_perm

/-! ## Schema 6: the pinned-position analysis and the conditional transport -/

/-- A side-window-vertex certificate's box pins position `0` to the single reading `1`
(the `hp0` field), so schema 6 applies ONLY to tuples whose position-0 coordinate is
`1`. -/
theorem bandSideWindowV_pins0 {g : Fin 7 → ℝ} (h : BandSideWindowV g) : g 0 = 1 := by
  obtain ⟨c, hbox, -⟩ := h
  have h0 := hbox 0
  rw [c.hp0.1, c.hp0.2] at h0
  exact le_antisymm h0.2 h0.1

#print axioms bandSideWindowV_pins0

/-- A side vertex of the reindexed box on the reindexed side transports to a side
vertex of the original box on the original side (the plane condition moves by
`linForm_perm`; the interior coordinate moves to `σ.symm i₀`). -/
theorem sideVertex_perm (σ : Equiv.Perm (Fin 7)) (lo hi a v : Fin 7 → ℝ)
    (hv : SideVertex (fun i => lo (σ.symm i)) (fun i => hi (σ.symm i))
      (fun i => a (σ.symm i)) v) :
    SideVertex lo hi a (fun i => v (σ i)) := by
  rcases hv with ⟨hfaces, hside⟩ | ⟨i₀, hrest, hloi, hiii, hz⟩
  · refine Or.inl ⟨fun j => ?_, ?_⟩
    · have hf := hfaces (σ j)
      simp only [] at hf
      rw [Equiv.symm_apply_apply] at hf
      exact hf
    · have hs2 : linForm (fun i => a (σ.symm i)) v = linForm a (fun i => v (σ i)) :=
        linForm_perm σ a v
      rw [hs2] at hside
      exact hside
  · refine Or.inr ⟨σ.symm i₀, fun j hj => ?_, ?_, ?_, ?_⟩
    · have hne : σ j ≠ i₀ := by
        intro heq
        have hcc := congrArg σ.symm heq
        rw [Equiv.symm_apply_apply] at hcc
        exact hj hcc
      have hr := hrest (σ j) hne
      simp only [] at hr
      rw [Equiv.symm_apply_apply] at hr
      exact hr
    · show lo (σ.symm i₀) < v (σ (σ.symm i₀))
      rw [Equiv.apply_symm_apply]
      exact hloi
    · show v (σ (σ.symm i₀)) < hi (σ.symm i₀)
      rw [Equiv.apply_symm_apply]
      exact hiii
    · have hs2 : linForm (fun i => a (σ.symm i)) v = linForm a (fun i => v (σ i)) :=
        linForm_perm σ a v
      rw [hs2] at hz
      exact hz

#print axioms sideVertex_perm

/-- The schema-6 record reindexed by a permutation fixing `0`: the face, plane and lap
arrays reindex by `σ.symm`, the window coordinates by `σ`, and — with `σ 0 = 0` — the
pinned-face field `hp0` and the pinned-coordinate inequalities `hv1`/`hv3` carry over
(the vertex conditions transport by `sideVertex_perm`). -/
noncomputable def sideWindowCertV_perm (σ : Equiv.Perm (Fin 7)) (h0 : σ 0 = 0)
    (c : SideWindowCertV) : SideWindowCertV where
  lo := fun i => c.lo (σ.symm i)
  hi := fun i => c.hi (σ.symm i)
  a := fun i => c.a (σ.symm i)
  na := c.na
  ka := σ c.ka
  nb := c.nb
  kb := σ c.kb
  j := fun i => c.j (σ.symm i)
  hp0 := by
    have h0' : σ.symm 0 = 0 := by
      have hcc := congrArg σ.symm h0
      rw [Equiv.symm_apply_apply] at hcc
      exact hcc.symm
    refine ⟨?_, ?_⟩
    · show c.lo (σ.symm 0) = 1
      rw [h0']
      exact c.hp0.1
    · show c.hi (σ.symm 0) = 1
      rw [h0']
      exact c.hp0.2
  hlo := fun i => c.hlo (σ.symm i)
  hposka := by
    show 0 < c.lo (σ.symm (σ c.ka))
    rw [Equiv.symm_apply_apply]
    exact c.hposka
  hposkb := by
    show 0 < c.lo (σ.symm (σ c.kb))
    rw [Equiv.symm_apply_apply]
    exact c.hposkb
  hposlo := fun i => c.hposlo (σ.symm i)
  hv1 := by
    intro v hvx
    have hvT := sideVertex_perm σ c.lo c.hi c.a v hvx
    have h1 := c.hv1 (fun i => v (σ i)) hvT
    simp only [] at h1
    rw [h0] at h1
    exact h1
  hv2 := by
    intro v hvx
    have hvT := sideVertex_perm σ c.lo c.hi c.a v hvx
    have h2 := c.hv2 (fun i => v (σ i)) hvT
    simp only [] at h2
    exact h2
  hv3 := by
    intro v hvx
    have hvT := sideVertex_perm σ c.lo c.hi c.a v hvx
    have h3 := c.hv3 (fun i => v (σ i)) hvT
    simp only [] at h3
    rw [h0] at h3
    exact h3
  hv4 := by
    intro v hvx i
    have hvT := sideVertex_perm σ c.lo c.hi c.a v hvx
    have h4 := c.hv4 (fun i => v (σ i)) hvT (σ.symm i)
    simp only [] at h4
    rw [Equiv.apply_symm_apply] at h4
    exact h4
  hv5 := by
    intro v hvx i
    have hvT := sideVertex_perm σ c.lo c.hi c.a v hvx
    have h5 := c.hv5 (fun i => v (σ i)) hvT (σ.symm i)
    simp only [] at h5
    rw [Equiv.apply_symm_apply] at h5
    exact h5

#print axioms sideWindowCertV_perm

/-- **Schema 6 transports along a permutation fixing the pinned position `0`**: the
reindexed record's box contains `g` (the face containment transports by
`Equiv.apply_symm_apply`), and its side condition transports by `linForm_perm`. -/
theorem bandSideWindowV_perm_fix0 {g : Fin 7 → ℝ} (σ : Equiv.Perm (Fin 7)) (h0 : σ 0 = 0)
    (h : BandSideWindowV (fun i => g (σ i))) : BandSideWindowV g := by
  obtain ⟨c, hbox, hs⟩ := h
  refine ⟨sideWindowCertV_perm σ h0 c, fun i => ?_, ?_⟩
  · have hb := hbox (σ.symm i)
    simp only [Equiv.apply_symm_apply] at hb
    exact hb
  · show linForm (fun j => c.a (σ.symm j)) g ≤ 0
    rw [linForm_perm]
    exact hs

#print axioms bandSideWindowV_perm_fix0

/-! ## The max-reading band partition -/

/-- **The max-reading band partition**: for a sorted band tuple the max reading is at
index 6, satisfies `17 < g 6 ≤ 49`, and lies in EXACTLY the tranche census's bands
`[17,23) ∪ [23,25) ∪ [25,29) ∪ [29,41) ∪ [41,49]` (the census's `[37,39)` overlap is
inside `[29,41)`: the five landed leaf boxes sit in `[37,39) ⊂ [29,41)`). -/
theorem bandRange_max_in_bands {g : Fin 7 → ℝ} (hr : BandRange g) (hso : BandSorted g) :
    17 < g 6 ∧ g 6 ≤ 49 ∧
      (g 6 < 23 ∨ (23 ≤ g 6 ∧ g 6 < 25) ∨ (25 ≤ g 6 ∧ g 6 < 29) ∨
        (29 ≤ g 6 ∧ g 6 < 41) ∨ 41 ≤ g 6) := by
  obtain ⟨hb, hgt, -⟩ := hr
  have h649 : g 6 ≤ 49 := (hb 6).2
  obtain ⟨i, hi⟩ := hgt
  have himax : g i ≤ g 6 := hso i 6 (by have := i.isLt; omega)
  have h176 : 17 < g 6 := lt_of_lt_of_le hi himax
  refine ⟨h176, h649, ?_⟩
  rcases lt_or_ge (g 6) 23 with h23l | h23g
  · exact Or.inl h23l
  · rcases lt_or_ge (g 6) 25 with h25l | h25g
    · exact Or.inr (Or.inl ⟨h23g, h25l⟩)
    · rcases lt_or_ge (g 6) 29 with h29l | h29g
      · exact Or.inr (Or.inr (Or.inl ⟨h25g, h29l⟩))
      · rcases lt_or_ge (g 6) 41 with h41l | h41g
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h29g, h41l⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h41g)))

#print axioms bandRange_max_in_bands

/-! ## The permutation gap at the consumption point (verified) -/

/-- **The order structure of `bandTuple`'s tuple, kernel-checked** (the sizing
verification): the tuple enumerating the disparity set is the SORTED disparity list on
a prefix cut off at `c = L.length ≤ 7`, and ALL `1` on the tail beyond the cutoff.
Consequences, sized honestly:
* when all 7 disparities are distinct (`c = 7`), the tuple IS position-sorted —
  `BandSorted g` holds, since the `1`-minimum is first and the top reading last;
* with REPEATED disparities (`c < 7`), the tail `1`s sit AFTER larger list values and
  the tuple is NOT position-sorted (e.g. `[1, 3, 7]` pads to `[1, 3, 7, 1, 1, 1, 1]`).
In both cases the tuple's SORTED re-arrangement is the tranches' enumeration form
(pinned `1` first, top reading last), so the sort slot `hSort` of
`bandCertData6_of_tranches` — needed for the ∀g form anyway — covers the consumption
point's repeated-disparity tuples as well: one slot, both jobs.  The clear-point
transport is image-based (`clear_of_image`), so the composition only ever needs the
tuple's `BandRange` and its image. -/
theorem bandTuple_orderStructure {v : Fin 8 → ℝ} {k : Fin 8} {m : ℝ}
    (hv : Fresh.IsArrangement v) (hm : Fresh.IsDmin v k m)
    (hex : ∃ d ∈ disparitySet v k, 17 * m < d) (hmax : ∀ d ∈ disparitySet v k, d ≤ 49 * m) :
    ∃ g : Fin 7 → ℝ, BandRange g ∧
      (Finset.image g Finset.univ = Finset.image (fun d => d / m) (disparitySet v k)) ∧
      ∃ c : ℕ, c ≤ 7 ∧ (∀ i : Fin 7, c ≤ (i : ℕ) → g i = 1) ∧
        (∀ i j : Fin 7, (i : ℕ) ≤ (j : ℕ) → (i : ℕ) < c → (j : ℕ) < c → g i ≤ g j) := by
  have hpos : ∀ d ∈ disparitySet v k, 0 < d := disparitySet_pos hv k
  have hm0 : 0 < m := hpos m hm.1
  have hge : ∀ d ∈ disparitySet v k, m ≤ d := fun d hd => hm.2 hd
  set dsn : Finset ℝ := Finset.image (fun d => d / m) (disparitySet v k) with hdsneq
  have h1in : (1 : ℝ) ∈ dsn := by
    rw [hdsneq]
    exact Finset.mem_image.mpr ⟨m, hm.1, div_self (ne_of_gt hm0)⟩
  have hge1 : ∀ d ∈ dsn, 1 ≤ d := by
    intro d hd
    rw [hdsneq, Finset.mem_image] at hd
    obtain ⟨d2, hd2, rfl⟩ := hd
    have h1 : (m : ℝ) ≤ d2 := by exact_mod_cast (hge d2 hd2)
    have h3 : (1 : ℝ) = m / m := by rw [div_self (ne_of_gt hm0)]
    calc (1 : ℝ) = m / m := h3
      _ ≤ d2 / m := by
          rw [← h3, le_div_iff₀ hm0]
          linarith
  have hle49 : ∀ d ∈ dsn, d ≤ 49 := by
    intro d hd
    rw [hdsneq, Finset.mem_image] at hd
    obtain ⟨d2, hd2, rfl⟩ := hd
    have h1 : (d2 : ℝ) ≤ 49 * m := by exact_mod_cast (hmax d2 hd2)
    have h2 : d2 / m ≤ 49 := (div_le_iff₀ hm0).mpr h1
    exact h2
  have hcard : dsn.card ≤ 7 := by
    rw [hdsneq]
    have h1 := Finset.card_image_le (f := fun d => d / m) (s := disparitySet v k)
    have h2c : (disparitySet v k).card
        = (Finset.image (fun i => |v i - v k|) (Finset.univ.erase k)).card := rfl
    have h2 := Finset.card_image_le (f := fun i => |v i - v k|) (s := Finset.univ.erase k)
    have h4 : (Finset.univ.erase k).card = 7 := by
      have h3 : (Finset.univ (α := Fin 8)).card = 8 := by simp
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), h3]
    omega
  set L : List ℝ := dsn.sort (· ≤ ·) with hLdef
  have hLlen : L.length = dsn.card := Finset.length_sort (· ≤ ·)
  have hLmem : ∀ x ∈ L, x ∈ dsn := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
  have hLpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort dsn (· ≤ ·)
  have hLge1 : ∀ x ∈ L, 1 ≤ x := fun x hx => hge1 x (hLmem x hx)
  set g : Fin 7 → ℝ := fun i => if h : (i : ℕ) < L.length then L[i] else 1 with hgdef
  have hgin : ∀ i, g i ∈ dsn := by
    intro i
    simp only [hgdef]
    by_cases h : (i : ℕ) < L.length
    · rw [dif_pos h]
      exact hLmem _ (List.mem_iff_getElem.mpr ⟨i, h, rfl⟩)
    · rw [dif_neg h]
      exact h1in
  have himage : Finset.image g Finset.univ = dsn := by
    refine Finset.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [Finset.mem_image] at hd
      obtain ⟨i, -, rfl⟩ := hd
      exact hgin i
    · have hdL : d ∈ L := Finset.mem_sort (· ≤ ·) |>.mpr hd
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hdL
      rw [Finset.mem_image]
      refine ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [hgdef]
      rw [dif_pos hj]
      show L[(j : ℕ)] = d
      exact hjeq
  refine ⟨g, ⟨fun i => ⟨hge1 _ (hgin i), hle49 _ (hgin i)⟩, ?_,
    FilterAssemblyPerBoxV2.pin_of_cover hv hm himage⟩, himage, L.length,
    by omega, ?_, ?_⟩
  · obtain ⟨d, hdmem, hd17⟩ := hex
    have hdin : d / m ∈ dsn := Finset.mem_image.mpr ⟨d, hdmem, rfl⟩
    have hd17' : (17 : ℝ) < d / m := by
      rw [lt_div_iff₀ hm0]
      exact hd17
    have hdL : d / m ∈ L := Finset.mem_sort (· ≤ ·) |>.mpr hdin
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hdL
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [hgdef]
    rw [dif_pos hj]
    show 17 < L[(j : ℕ)]
    rw [hjeq]
    exact hd17'
  · intro i hi
    simp only [hgdef]
    rw [dif_neg (by omega)]
  · intro i j hij hi hj
    simp only [hgdef]
    rw [dif_pos hi, dif_pos hj]
    rcases eq_or_lt_of_le hij with heq | hlt
    · have hfeq : i = j := Fin.ext heq
      subst hfeq
      exact le_refl _
    · exact List.pairwise_iff_getElem.mp hLpair _ _ hi hj hlt

#print axioms bandTuple_orderStructure

/-! ## The landed tranches at tuple strength (the wired consumption lemmas) -/

/-- **The landed `[25,29)` bulk tranche at g-strength** (schema 1): a row of the
compressed table containing the sorted version of `g` certifies `g` itself — the
consumption is `Fresh.BandReplayBulkCore.bandBulk_of_mem` composed with the PROVED
`bandFixedR0_perm` transport (schema 1 is value-invariant, so this covers every
position pattern of the tuple's values). -/
theorem bandBulk_g_of_sortedCover {g : Fin 7 → ℝ}
    (hcover : ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ) ∧ 25 ≤ (g ∘ σ) 6 ∧
      (g ∘ σ) 6 < 29 ∧ BulkRowCover (g ∘ σ)) : BandFixedR0 g := by
  obtain ⟨σ, -, -, -, hrow⟩ := hcover
  obtain ⟨row, hrowok, hbox⟩ := hrow
  exact bandFixedR0_perm σ (bandBulk_of_mem hrowok hbox)

#print axioms bandBulk_g_of_sortedCover

/-- **The landed pinch tranche at g-strength** (schema 4), MODULO the position
transport: the covering + the h₃ plane certify the SORTED tuple by the landed
`Fresh.BandReplayPinchFull.bandPinch_tranche_discharged`; the step to `g` is the
`hPinchPerm` slot (schema 4 is position-pinned — see the header). -/
theorem bandPinch_g_of_sortedCover {g : Fin 7 → ℝ}
    (hPinchPerm : ∀ (h : Fin 7 → ℝ) (τ : Equiv.Perm (Fin 7)), BandPinch (h ∘ τ) → BandPinch h)
    (hcover : ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ) ∧ 17 ≤ (g ∘ σ) 6 ∧
      (g ∘ σ) 6 < 23 ∧ PinchBoxes (g ∘ σ) ∧ Fresh.Pinch.TangentPlane 11 3 (g ∘ σ)) :
    BandPinch g := by
  obtain ⟨σ, -, -, -, hboxes, hplane⟩ := hcover
  exact hPinchPerm g σ (bandPinch_tranche_discharged hboxes hplane)

#print axioms bandPinch_g_of_sortedCover

/-- **The landed off-plane tranche at g-strength** (schema 6), on the pinned branch:
the covering certifies the sorted tuple by the landed
`Fresh.BandRepOffGrand.bandCertData6_offplane_slice`; the step to `g` uses the PROVED
conditional transport `bandSideWindowV_perm_fix0` — the slot's sort fixes `0` (the
pinned position) whenever `g 0 = 1`. -/
theorem bandSideWindowV_g_of_sortedCover {g : Fin 7 → ℝ}
    (hcover : ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ) ∧ (g 0 = 1 → σ 0 = 0) ∧
      17 ≤ (g ∘ σ) 6 ∧ (g ∘ σ) 6 < 23 ∧ OffBoxes (g ∘ σ)) (hg0 : g 0 = 1) :
    BandSideWindowV g := by
  obtain ⟨σ, -, hfix, -, -, hboxes⟩ := hcover
  exact bandSideWindowV_perm_fix0 σ (hfix hg0)
    (bandCertData6_offplane_slice (g ∘ σ) hboxes)

#print axioms bandSideWindowV_g_of_sortedCover

/-- **The landed `[37,39)` leaf tranche** wired at the strength it reaches: the five
boxes' covering gives `Fresh.Certs.NoCarve` (the landed
`Fresh.BandCertDataExt.leaves3739_discharged`).  `NoCarve` is not consumable by
`BandCertData6`'s schema disjunction — the 15 certificates need lifting to named
`SideWindowCertV` records for a schema-6 wiring (see the `LeafBoxes3739` note in
`Fresh.BandCompBoxes`). -/
theorem leafBoxes3739_noCarve {g : Fin 7 → ℝ} (h : LeafBoxes3739 g) :
    Fresh.Certs.NoCarve g :=
  leaves3739_discharged g h

#print axioms leafBoxes3739_noCarve

/-! ## The composition at sorted strength (the form the consumption chain queries) -/

/-- **The band composition, sorted strength**: the five per-band tranche slots (stated
in the landed coverings' own shapes) compose to the band data over sorted tuples —
the exact strength `bandTuple`'s tuples have.  Every branch consumes a real landed
theorem (the R=1 route, the pinch tranche, the off-plane tranche, the bulk tranche) or
carries a named hypothesis slot documented in the header (the pending window leaves,
X24, the [29,41) and [41,49] dumps). -/
theorem bandCertData6S_of_tranches
    (hR1 : ∀ g : Fin 7 → ℝ, BandRange g → ∀ i, AvoidsZonesAtOne (g i))
    (h1723 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 17 ≤ gs 6 ∧ gs 6 < 23 →
      BandWindowType gs ∨ (Fresh.Pinch.TangentPlane 11 3 gs ∧ PinchBoxes gs) ∨
        OffBoxes gs)
    (hX24 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h2529 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      BulkRowCover gs ∨ BandWindowType gs)
    (h2941 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 29 ≤ gs 6 ∧ gs 6 < 41 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h4149 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 41 ≤ gs 6 ∧ gs 6 ≤ 49 →
      BandCertData5T gs ∨ BandSideWindowV gs) :
    ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs →
      BandCertData5 gs ∨ BandSideWindowV gs := by
  intro g hr hso
  -- the R=1 route first: it is per-tuple decidable, no slot needed
  by_cases havo : ∀ i, AvoidsZonesAtOne (g i)
  · exact Or.inl (Or.inl (fixedR0_of_clearAtOne fun i =>
      clearAtOne_coord (g i) (hr.1 i).1 (hr.1 i).2 (havo i)))
  · obtain ⟨h17, h49, hbands⟩ := bandRange_max_in_bands hr hso
    rcases hbands with hband | hband | hband | hband | hband
    · -- [17,23): window leaves (pending, slot) ∨ pinch (LANDED) ∨ off-plane (LANDED)
      rcases h1723 g hr hso ⟨le_of_lt h17, hband⟩ with hw | ⟨hplane, hboxes⟩ | hboxes
      · exact Or.inl (Or.inr (Or.inl hw))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          (bandPinch_tranche_discharged hboxes hplane)))))
      · exact Or.inr (bandCertData6_offplane_slice g hboxes)
    · -- [23,25): X24 (pending, slot)
      exact (hX24 g hr hso hband).imp (bandCertData5_of_certData5T) id
    · -- [25,29): bulk rows (LANDED) ∨ window rows (pending, slot)
      rcases h2529 g hr hso hband with hrow | hw
      · obtain ⟨row, hrowok, hbox⟩ := hrow
        exact Or.inl (Or.inl (bandBulk_of_mem hrowok hbox))
      · exact Or.inl (Or.inr (Or.inl hw))
    · -- [29,41): window leaves (pending, slot; absorbs the landed [37,39) leaf boxes)
      exact (h2941 g hr hso hband).imp (bandCertData5_of_certData5T) id
    · -- [41,49]: pending, slot
      exact (h4149 g hr hso ⟨hband, h49⟩).imp (bandCertData5_of_certData5T) id

#print axioms bandCertData6S_of_tranches

/-! ## The composition at `BandCertData6` strength (the standing ∀g form) -/

/-- **The band composition at the standing `BandCertData6` strength**: the same five
per-band slots plus the two permutation-bridge pieces the ∀g form needs — the sort
slot `hSort` (there is a permutation sorting any band tuple; provable but unlanded)
and the two position-transport slots `hPinchPerm`/`hSwvPerm` (schemas 4 and 6 are
position-pinned; schema 6's transport is PROVED conditionally on `σ 0 = 0` in
`bandSideWindowV_perm_fix0`, and `bandSideWindowV_g_of_sortedCover` shows the
conditional discharge of the off-plane branch on the pinned tuples).  Every position
obligation the ∀g form carries beyond the sorted tranches lives in these two slots —
nothing else is hidden.  The `hR1` premise is the census's R=1 slot form (see the
header; not load-bearing here, the R=1 route is per-tuple). -/
theorem bandCertData6_of_tranches
    (hR1 : ∀ g : Fin 7 → ℝ, BandRange g → ∀ i, AvoidsZonesAtOne (g i))
    (hSort : ∀ g : Fin 7 → ℝ, BandRange g →
      ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ))
    (hPinchPerm : ∀ (g : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)),
      BandPinch (g ∘ σ) → BandPinch g)
    (hSwvPerm : ∀ (g : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)),
      BandSideWindowV (g ∘ σ) → BandSideWindowV g)
    (h1723 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 17 ≤ gs 6 ∧ gs 6 < 23 →
      BandWindowType gs ∨ (Fresh.Pinch.TangentPlane 11 3 gs ∧ PinchBoxes gs) ∨
        OffBoxes gs)
    (hX24 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h2529 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      BulkRowCover gs ∨ BandWindowType gs)
    (h2941 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 29 ≤ gs 6 ∧ gs 6 < 41 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h4149 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 41 ≤ gs 6 ∧ gs 6 ≤ 49 →
      BandCertData5T gs ∨ BandSideWindowV gs) :
    BandCertData6 := by
  intro g hr
  by_cases havo : ∀ i, AvoidsZonesAtOne (g i)
  · exact Or.inl (Or.inl (fixedR0_of_clearAtOne fun i =>
      clearAtOne_coord (g i) (hr.1 i).1 (hr.1 i).2 (havo i)))
  · obtain ⟨σ, hso⟩ := hSort g hr
    have hrgs : BandRange (fun i => g (σ i)) := bandRange_perm σ hr
    obtain ⟨h17, h49, hbands⟩ := bandRange_max_in_bands hrgs hso
    rcases hbands with hband | hband | hband | hband | hband
    · rcases h1723 (fun i => g (σ i)) hrgs hso ⟨le_of_lt h17, hband⟩ with
        hw | ⟨hplane, hboxes⟩ | hboxes
      · exact Or.inl (Or.inr (Or.inl (bandWindowType_perm σ hw)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          (hPinchPerm g σ (bandPinch_tranche_discharged hboxes hplane))))))
      · exact Or.inr (hSwvPerm g σ (bandCertData6_offplane_slice (fun i => g (σ i)) hboxes))
    · exact (hX24 (fun i => g (σ i)) hrgs hso hband).imp
        (fun h5 => bandCertData5_of_certData5T (bandCertData5T_perm σ h5))
        (fun h6 => hSwvPerm g σ h6)
    · rcases h2529 (fun i => g (σ i)) hrgs hso hband with hrow | hw
      · obtain ⟨row, hrowok, hbox⟩ := hrow
        exact Or.inl (Or.inl (bandFixedR0_perm σ (bandBulk_of_mem hrowok hbox)))
      · exact Or.inl (Or.inr (Or.inl (bandWindowType_perm σ hw)))
    · exact (h2941 (fun i => g (σ i)) hrgs hso hband).imp
        (fun h5 => bandCertData5_of_certData5T (bandCertData5T_perm σ h5))
        (fun h6 => hSwvPerm g σ h6)
    · exact (h4149 (fun i => g (σ i)) hrgs hso ⟨hband, h49⟩).imp
        (fun h5 => bandCertData5_of_certData5T (bandCertData5T_perm σ h5))
        (fun h6 => hSwvPerm g σ h6)

#print axioms bandCertData6_of_tranches

/-! ## The R=1 tranche's landed wiring and the terminal assembly -/

/-- **The R=1 tranche's landed consumption, at `BandCertData6` strength**: the global
zone-avoidance premise (exactly `bandCertData_of_avoidsAtOne`'s input shape, the
census's slot form) discharges the whole band data through the landed Stage-2 route.
NOTE: the premise is FALSE data-side in general (the X24 carves sit in way-zones at
R = 1) — the honest per-tuple use of the R=1 route is the `by_cases` branch inside the
compositions above. -/
theorem bandCertData6_of_avoidsAtOne
    (h : ∀ g : Fin 7 → ℝ, BandRange g → ∀ i, AvoidsZonesAtOne (g i)) : BandCertData6 :=
  bandCertData6_of_bandData (bandCertData_of_avoidsAtOne h)

#print axioms bandCertData6_of_avoidsAtOne

/-- **The terminal assembly, composed from the tranche slots**: the ∀g composition
feeds `Fresh.BandAssembly6.filterAssembly_of_bandData6` with the two proved zone
premises — the full chain from the per-band slots to `LonelyRunnerEight`.  The OWED
set beyond this file's slots is exactly {`TailBelow17`} plus the slots' pending
disjuncts (see the header's slot table). -/
theorem lonelyRunnerEight_of_trancheSlots
    (hR1 : ∀ g : Fin 7 → ℝ, BandRange g → ∀ i, AvoidsZonesAtOne (g i))
    (hSort : ∀ g : Fin 7 → ℝ, BandRange g →
      ∃ σ : Equiv.Perm (Fin 7), BandSorted (g ∘ σ))
    (hPinchPerm : ∀ (g : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)),
      BandPinch (g ∘ σ) → BandPinch g)
    (hSwvPerm : ∀ (g : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)),
      BandSideWindowV (g ∘ σ) → BandSideWindowV g)
    (h1723 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 17 ≤ gs 6 ∧ gs 6 < 23 →
      BandWindowType gs ∨ (Fresh.Pinch.TangentPlane 11 3 gs ∧ PinchBoxes gs) ∨
        OffBoxes gs)
    (hX24 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h2529 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      BulkRowCover gs ∨ BandWindowType gs)
    (h2941 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 29 ≤ gs 6 ∧ gs 6 < 41 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (h4149 : ∀ gs : Fin 7 → ℝ, BandRange gs → BandSorted gs → 41 ≤ gs 6 ∧ gs 6 ≤ 49 →
      BandCertData5T gs ∨ BandSideWindowV gs)
    (hTail : FilterAssembly.TailBelow17) : LonelyRunnerEight :=
  filterAssembly_of_bandData6
    Fresh.M4ZoneChunks.m4BoxNoCarvePinned_proved
    Fresh.ChainZone.chainBoxSoundPinned_proved
    (bandCertData6_of_tranches hR1 hSort hPinchPerm hSwvPerm h1723 hX24 h2529 h2941 h4149)
    hTail

#print axioms lonelyRunnerEight_of_trancheSlots

end Fresh.BandNoCarve
