import Fresh.X24Params_T01
import Fresh.X24Params_T02
import Fresh.X24Params_T03
import Fresh.X24Params_T04
import Fresh.X24Params_T05
import Fresh.X24Params_T06
import Fresh.X24Params_T07
import Fresh.X24Params_T08

/-!
# The X24 tier-1 grand disjunction

The eight params chunks (`Fresh.X24Params_T01..T08`, 12,671 uniform-lap rows of the
tier-1 covering of the X24 (23,25) tranche) compose into one covering-conditional
theorem: an arrangement boxed at any covered row's cell faces carries `BandCertData5T`
— the hX24 slot's conclusion shape (`Fresh.BandComp.lean`: the slot's
`BandCertData5T gs ∨ BandSideWindowV gs` takes this half via `.imp` and leaves the
schema-6 split-tranche route the other disjunct).

Covering status (rule 7(b), the BandRepOffGrand header form): this theorem is an
implication over the RECORDED rows; the band-wide covering claim (every sorted
normalized tuple with `23 ≤ ρ₇ < 25` whose readings avoid the 36,779 split-region
straddlers lies in some row's range product) is data-side [PROVISIONAL: covering],
pending the schema-6 split-tranche landing.
-/

namespace Fresh.X24Tranche

set_option maxRecDepth 800000

/-- The tier-1 covering-conditional form: boxed at any covered row's cell faces, the
arrangement carries the transportable certificate disjunct. -/
theorem x24_tranche_cover (g : Fin 7 → ℝ)
    (h : (∃ k : Fin 7 → ℤ, ∃ pr ∈ paramsT01,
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
            (∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) ∧ paramsFaces pr k g)) :
    Fresh.BandNoCarve.BandCertData5T g := by
  rcases h with ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ |
    ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩ |
    ⟨k, pr, hm, hr, hf⟩ | ⟨k, pr, hm, hr, hf⟩
  · exact chunkCover_T01 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T02 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T03 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T04 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T05 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T06 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T07 k g ⟨pr, hm, hr, hf⟩
  · exact chunkCover_T08 k g ⟨pr, hm, hr, hf⟩

#print axioms Fresh.X24Tranche.x24_tranche_cover

end Fresh.X24Tranche
