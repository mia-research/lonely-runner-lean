import Fresh.X24Grand
import Fresh.X24Split_S01
import Fresh.X24Split_S02
import Fresh.X24Split_S03
import Fresh.X24Split_S04
import Fresh.X24Split_S05
import Fresh.X24Split_S06
import Fresh.X24Split_S07
import Fresh.X24Split_S08
import Fresh.X24Split_S09
import Fresh.X24Split_S10
import Fresh.X24Split_S11
import Fresh.X24Split_S12
import Fresh.X24Split_S13
import Fresh.X24Split_S14
import Fresh.X24Split_S15
import Fresh.X24Split_S16
import Fresh.X24Split_S17
import Fresh.X24Split_S18
import Fresh.X24Split_S19
import Fresh.X24Split_S20
import Fresh.X24Split_S21
import Fresh.X24Split_S22
import Fresh.X24Split_S23
import Fresh.X24Split_S24
import Fresh.X24Split_S25
import Fresh.X24Split_S26
import Fresh.X24Split_S27
import Fresh.X24Split_S28
import Fresh.X24Split_S29
import Fresh.X24Split_S30
import Fresh.X24Split_S31
import Fresh.X24Split_S32
import Fresh.X24Split_S33
import Fresh.X24Split_S34
import Fresh.X24Split_S35
import Fresh.X24Split_S36
import Fresh.X24Split_S37

/-!
# The X24 tranche wired into `Fresh.BandComp`'s `hX24` slot (E992)

Written 2026-11-29.  New file; nothing existing is edited.

`Fresh.X24Grand.x24_tranche_cover` (the tier-1 row tranche, chunks T01..T08) and
the split grand-tranche chunks `chunkCover_S01..S37` (the 36,779 slot roots
with no tier-1 row) both conclude `Fresh.BandNoCarve.BandCertData5T`.  This file
wraps their two piece disjunctions as `X24RowCover g` (verbatim) and
`X24SplitCover g` (generated), and discharges `BandComp`'s `hX24` slot shape,

    ∀ gs, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
      BandCertData5T gs ∨ BandSideWindowV gs,

by cases on `X24RowCover g ∨ X24SplitCover g` (`exact` per disjunct).

COVERING STATUS (rule 7(b)) — honest note: the slot is discharged **given** the
band-wide covering claim `hcovering : ∀ gs, BandRange gs → BandSorted gs →
23 ≤ gs 6 ∧ gs 6 < 25 → X24RowCover gs ∨ X24SplitCover gs`, which stays
**data-side** [PROVISIONAL: covering]: it says every sorted tuple with top
reading in [23,25) lies in a tier-1 row or a split-chunk row's range product,
the two tranches' enumeration claims, audited exact at generation, not re-proved
here.  The `BandSideWindowV` disjunct is untouched (schema 6's own route).

Grades: every theorem here is an [L] implication over the landed tranche
theorems (whose covering tags carry per their headers).  Nothing existing is
edited.
-/

namespace Fresh.X24TrancheWire

open Fresh.X24Tranche

set_option maxRecDepth 800000 in
/-- **The tier-1 row tranche's covering predicate**, verbatim as
`x24_tranche_cover`'s hypothesis. -/
def X24RowCover (g : Fin 7 → ℝ) : Prop :=
(∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT01,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT02,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT03,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT04,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT05,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT06,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT07,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g) ∨
         (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT08,
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g)

set_option maxRecDepth 800000 in
/-- **The split grand-tranche's covering predicate**: the 37 chunk
disjunctions, one `chunkCover_SNN` hypothesis each. -/
def X24SplitCover (g : Fin 7 → ℝ) : Prop :=
(∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS01,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS02,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS03,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS04,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS05,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS06,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS07,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS08,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS09,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS10,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS11,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS12,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS13,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS14,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS15,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS16,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS17,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS18,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS19,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS20,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS21,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS22,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS23,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS24,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS25,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS26,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS27,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS28,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS29,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS30,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS31,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS32,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS33,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS34,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS35,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS36,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g) ∨ ((∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS37,
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g)))))))))))))))))))))))))))))))))))))

/-- **The split side discharges** through the chunks' own totalities. -/
theorem splitCover_discharge (g : Fin 7 → ℝ) (h : X24SplitCover g) :
    Fresh.BandNoCarve.BandCertData5T g := by
  rcases h with ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩
  · exact chunkCover_S01 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S02 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S03 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S04 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S05 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S06 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S07 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S08 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S09 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S10 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S11 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S12 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S13 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S14 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S15 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S16 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S17 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S18 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S19 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S20 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S21 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S22 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S23 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S24 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S25 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S26 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S27 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S28 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S29 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S30 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S31 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S32 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S33 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S34 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S35 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S36 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_S37 k g ⟨pr, hm, hr, hf⟩

/-- **The row side discharges** through `x24_tranche_cover`. -/
theorem rowCover_discharge (g : Fin 7 → ℝ) (h : X24RowCover g) :
    Fresh.BandNoCarve.BandCertData5T g :=
  x24_tranche_cover g h

/-- **The `hX24` slot discharged**: cases on `X24RowCover g ∨ X24SplitCover g`
given the band-wide covering (data-side, see the header). -/
theorem hX24_discharge
    (hcovering : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
        X24RowCover gs ∨ X24SplitCover gs)
    (gs : Fin 7 → ℝ) (hr : Fresh.BandNoCarve.BandRange gs)
    (hso : Fresh.BandNoCarve.BandSorted gs) (hb : 23 ≤ gs 6 ∧ gs 6 < 25) :
    Fresh.BandNoCarve.BandCertData5T gs ∨ Fresh.BandNoCarve.BandSideWindowV gs := by
  rcases hcovering gs hr hso hb with hrow | hsplit
  · exact Or.inl (rowCover_discharge gs hrow)
  · exact Or.inl (splitCover_discharge gs hsplit)

/-- **The slot discharged with the landed tranche theorems instantiated.** -/
theorem hX24_discharged
    (hcovering : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 →
        X24RowCover gs ∨ X24SplitCover gs)
    (gs : Fin 7 → ℝ) (hr : Fresh.BandNoCarve.BandRange gs)
    (hso : Fresh.BandNoCarve.BandSorted gs) (hb : 23 ≤ gs 6 ∧ gs 6 < 25) :
    Fresh.BandNoCarve.BandCertData5T gs ∨ Fresh.BandNoCarve.BandSideWindowV gs :=
  hX24_discharge hcovering gs hr hso hb

#print axioms Fresh.X24TrancheWire.rowCover_discharge
#print axioms Fresh.X24TrancheWire.splitCover_discharge
#print axioms Fresh.X24TrancheWire.hX24_discharge
#print axioms Fresh.X24TrancheWire.hX24_discharged

end Fresh.X24TrancheWire
