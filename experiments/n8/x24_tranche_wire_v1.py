"""Generate Fresh/X24Tranche.lean: the hX24 slot wiring (E992).

Inputs: Fresh/X24Grand.lean's x24_tranche_cover (the row tranche, chunks
T01..T08) and Fresh/X24Split_S01..S<NC> (the split chunks, one chunkCover_SNN
each).  Emits:

  X24RowCover g   — the row tranche's piece disjunction, verbatim
  X24SplitCover g — the 36-way split-chunk disjunction, generated
  splitCover_discharge — X24SplitCover g → BandCertData5T g (36-case rcases)
  hX24_discharge / hX24_discharged — the hX24 slot's form, BandCertData5T by
      cases on X24RowCover g ∨ X24SplitCover g (exact per disjunct)

Usage: python3 x24_tranche_wire_v1.py <nchunks>
"""

import sys

FRESH = "/Users/trendpalelei/Desktop/Math Ex/LonelyRunnerFresh".replace(
    "trendpalelei", "trentpalelei")

ROW_DISJ = "/tmp/x24row_disj.txt"

DISJUNCT = """(∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsS{nn},
    (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧
      paramsFaces pr k g)"""


def split_disj(nc):
    parts = [DISJUNCT.format(nn=f"{n:02d}") for n in range(1, nc + 1)]
    out = parts[-1]
    for p in parts[-2::-1]:
        out = f"{p} ∨ ({out})"
    return out


def rcases(nc):
    return "\n  ".join("· " + "rfl" for _ in range(0))  # placeholder unused


def main():
    nc = int(sys.argv[1])
    row = open(ROW_DISJ, encoding="utf-8").read()
    sd = split_disj(nc)
    cases = []
    for n in range(1, nc + 1):
        cases.append(f"  · exact chunkCover_S{n:02d} k g ⟨pr, hm, hr, hf⟩")
    cases_s = "\n".join(cases)
    pattern = " | ".join(
        f"⟨k, pr, hm, hr, hf⟩" for _ in range(1, nc + 1))

    imports = "\n".join(
        f"import Fresh.X24Split_S{n:02d}" for n in range(1, nc + 1))

    header = f'''import Fresh.X24Grand
{imports}

/-!
# The X24 tranche wired into `Fresh.BandComp`'s `hX24` slot (E992)

Written 2026-11-29.  New file; nothing existing is edited.

`Fresh.X24Grand.x24_tranche_cover` (the tier-1 row tranche, chunks T01..T08) and
the split grand-tranche chunks `chunkCover_S01..S{nc:02d}` (the 36,779 slot roots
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
{row}

set_option maxRecDepth 800000 in
/-- **The split grand-tranche's covering predicate**: the {nc} chunk
disjunctions, one `chunkCover_SNN` hypothesis each. -/
def X24SplitCover (g : Fin 7 → ℝ) : Prop :=
{sd}

/-- **The split side discharges** through the chunks' own totalities. -/
theorem splitCover_discharge (g : Fin 7 → ℝ) (h : X24SplitCover g) :
    Fresh.BandNoCarve.BandCertData5T g := by
  rcases h with {pattern}
{cases_s}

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
'''
    out = header.format(row=row, nc=nc, sd=sd, cases_s=cases_s, pattern=pattern)
    with open(f"{FRESH}/Fresh/X24Tranche.lean", "w", encoding="utf-8") as f:
        f.write(out)
    import os
    print("written:", os.path.getsize(f"{FRESH}/Fresh/X24Tranche.lean"), "bytes")


if __name__ == "__main__":
    main()
