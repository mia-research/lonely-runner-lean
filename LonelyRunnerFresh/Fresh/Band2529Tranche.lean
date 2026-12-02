import Fresh.BandWin2529Grand
import Fresh.BandWin2529RGrand2
import Fresh.BandComp

/-!
# The [25,29) tranche wired into `Fresh.BandComp`'s `h2529` slot

Written 2026-12-02.  New file; nothing existing is edited.

The band's two landed strata — the main window Grand
`Fresh.BandWin2529Grand` (19,534 recorded pieces over the certified
R0<1 roots, 153 chunks) and the resister Grand
`Fresh.BandWin2529RGrand2` (the two-level split, 11 sub-Grands, 1,103
chunks over the 75,897 resister boxes) — are wired into
`Fresh.BandComp`'s `h2529` slot in the `Fresh.Band1723Tranche`
pattern (E992).  The slot's exact shape (all three BandComp
consumers: `bandCertData6S_of_tranches`, `bandCertData6_of_tranches`,
`lonelyRunnerEight_of_trancheSlots`):

    ∀ gs, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      BulkRowCover gs ∨ BandWindowType gs

`Band2529Cover g` is the union of the two slot theorems' covering
hypotheses verbatim: the landed schema-1 bulk covering, OR the main
Grand's piece disjunction (`Band2529MainCov`, the exact hypothesis
chain of `Fresh.BandWin2529Grand.bandWin2529_slot` and
`bandWin2529_tranche`), OR the resister Grand's `subcovAll`
(`Fresh.BandWin2529RGrand2.bandWin2529R_slot`'s window hypothesis;
that slot theorem wraps the RSub chunk faces internally, so this file
needs no chunk namespace opens — only the two Grand imports).

COVERING STATUS (rule 7(b)) — honest note: the slot is discharged
**given** the band-wide covering claim `hcovering : ∀ gs, BandRange gs
→ BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 → Band2529Cover gs`, which
stays **data-side** [PROVISIONAL: covering]: data-side, the main
stratum's pieces cover the certified R0<1 root boxes of the exact
[25,29) re-dump and the resister pieces cover all 75,897 resister
boxes of the R0<1 stratum (audited exact at generation, per the two
Grand headers), so the ∀gs covering is the enumeration's claim (E918
item ledger), not re-proved here.  The covering-conditional form is
what BandComp's slot consumes: `h2529_discharge`/`h2529_discharged`
produce the slot's exact conclusion from the two landed slot theorems
— a schema-1 bulk row takes the slot's left disjunct directly, either
window stratum's piece cover gives `BandWindowType` — and the data
disjuncts of the other tranche slots (`BandCertData5T`,
`BandSideWindowV`) are untouched (schema 6's own route).

Grades: `tranche_instance`, `h2529_discharge` and `h2529_discharged`
are [L] implications over the landed slot/tranche theorems (whose own
grades carry the [PROVISIONAL: covering] tags per their Grand
headers).  Nothing existing is edited.
-/

namespace Fresh.Band2529Tranche

set_option maxRecDepth 800000 in
/-- **The main stratum's piece-cover disjunction**: the 153 chunks'
recorded-piece faces, verbatim as
`Fresh.BandWin2529Grand.bandWin2529_slot`'s (and
`bandWin2529_tranche`'s) window hypothesis. -/
def Band2529MainCov (g : Fin 7 → ℝ) : Prop :=
Fresh.BandWin2529Grand.gcov_0 g ∨ Fresh.BandWin2529Grand.gcov_1 g ∨ Fresh.BandWin2529Grand.gcov_2 g ∨ Fresh.BandWin2529Grand.gcov_3 g ∨ Fresh.BandWin2529Grand.gcov_4 g ∨ Fresh.BandWin2529Grand.gcov_5 g ∨ Fresh.BandWin2529Grand.gcov_6 g ∨ Fresh.BandWin2529Grand.gcov_7 g ∨ Fresh.BandWin2529Grand.gcov_8 g ∨ Fresh.BandWin2529Grand.gcov_9 g ∨ Fresh.BandWin2529Grand.gcov_10 g ∨ Fresh.BandWin2529Grand.gcov_11 g ∨ Fresh.BandWin2529Grand.gcov_12 g ∨ Fresh.BandWin2529Grand.gcov_13 g ∨ Fresh.BandWin2529Grand.gcov_14 g ∨ Fresh.BandWin2529Grand.gcov_15 g ∨ Fresh.BandWin2529Grand.gcov_16 g ∨ Fresh.BandWin2529Grand.gcov_17 g ∨ Fresh.BandWin2529Grand.gcov_18 g ∨ Fresh.BandWin2529Grand.gcov_19 g ∨ Fresh.BandWin2529Grand.gcov_20 g ∨ Fresh.BandWin2529Grand.gcov_21 g ∨ Fresh.BandWin2529Grand.gcov_22 g ∨ Fresh.BandWin2529Grand.gcov_23 g ∨ Fresh.BandWin2529Grand.gcov_24 g ∨ Fresh.BandWin2529Grand.gcov_25 g ∨ Fresh.BandWin2529Grand.gcov_26 g ∨ Fresh.BandWin2529Grand.gcov_27 g ∨ Fresh.BandWin2529Grand.gcov_28 g ∨ Fresh.BandWin2529Grand.gcov_29 g ∨ Fresh.BandWin2529Grand.gcov_30 g ∨ Fresh.BandWin2529Grand.gcov_31 g ∨ Fresh.BandWin2529Grand.gcov_32 g ∨ Fresh.BandWin2529Grand.gcov_33 g ∨ Fresh.BandWin2529Grand.gcov_34 g ∨ Fresh.BandWin2529Grand.gcov_35 g ∨ Fresh.BandWin2529Grand.gcov_36 g ∨ Fresh.BandWin2529Grand.gcov_37 g ∨ Fresh.BandWin2529Grand.gcov_38 g ∨ Fresh.BandWin2529Grand.gcov_39 g ∨ Fresh.BandWin2529Grand.gcov_40 g ∨ Fresh.BandWin2529Grand.gcov_41 g ∨ Fresh.BandWin2529Grand.gcov_42 g ∨ Fresh.BandWin2529Grand.gcov_43 g ∨ Fresh.BandWin2529Grand.gcov_44 g ∨ Fresh.BandWin2529Grand.gcov_45 g ∨ Fresh.BandWin2529Grand.gcov_46 g ∨ Fresh.BandWin2529Grand.gcov_47 g ∨ Fresh.BandWin2529Grand.gcov_48 g ∨ Fresh.BandWin2529Grand.gcov_49 g ∨ Fresh.BandWin2529Grand.gcov_50 g ∨ Fresh.BandWin2529Grand.gcov_51 g ∨ Fresh.BandWin2529Grand.gcov_52 g ∨ Fresh.BandWin2529Grand.gcov_53 g ∨ Fresh.BandWin2529Grand.gcov_54 g ∨ Fresh.BandWin2529Grand.gcov_55 g ∨ Fresh.BandWin2529Grand.gcov_56 g ∨ Fresh.BandWin2529Grand.gcov_57 g ∨ Fresh.BandWin2529Grand.gcov_58 g ∨ Fresh.BandWin2529Grand.gcov_59 g ∨ Fresh.BandWin2529Grand.gcov_60 g ∨ Fresh.BandWin2529Grand.gcov_61 g ∨ Fresh.BandWin2529Grand.gcov_62 g ∨ Fresh.BandWin2529Grand.gcov_63 g ∨ Fresh.BandWin2529Grand.gcov_64 g ∨ Fresh.BandWin2529Grand.gcov_65 g ∨ Fresh.BandWin2529Grand.gcov_66 g ∨ Fresh.BandWin2529Grand.gcov_67 g ∨ Fresh.BandWin2529Grand.gcov_68 g ∨ Fresh.BandWin2529Grand.gcov_69 g ∨ Fresh.BandWin2529Grand.gcov_70 g ∨ Fresh.BandWin2529Grand.gcov_71 g ∨ Fresh.BandWin2529Grand.gcov_72 g ∨ Fresh.BandWin2529Grand.gcov_73 g ∨ Fresh.BandWin2529Grand.gcov_74 g ∨ Fresh.BandWin2529Grand.gcov_75 g ∨ Fresh.BandWin2529Grand.gcov_76 g ∨ Fresh.BandWin2529Grand.gcov_77 g ∨ Fresh.BandWin2529Grand.gcov_78 g ∨ Fresh.BandWin2529Grand.gcov_79 g ∨ Fresh.BandWin2529Grand.gcov_80 g ∨ Fresh.BandWin2529Grand.gcov_81 g ∨ Fresh.BandWin2529Grand.gcov_82 g ∨ Fresh.BandWin2529Grand.gcov_83 g ∨ Fresh.BandWin2529Grand.gcov_84 g ∨ Fresh.BandWin2529Grand.gcov_85 g ∨ Fresh.BandWin2529Grand.gcov_86 g ∨ Fresh.BandWin2529Grand.gcov_87 g ∨ Fresh.BandWin2529Grand.gcov_88 g ∨ Fresh.BandWin2529Grand.gcov_89 g ∨ Fresh.BandWin2529Grand.gcov_90 g ∨ Fresh.BandWin2529Grand.gcov_91 g ∨ Fresh.BandWin2529Grand.gcov_92 g ∨ Fresh.BandWin2529Grand.gcov_93 g ∨ Fresh.BandWin2529Grand.gcov_94 g ∨ Fresh.BandWin2529Grand.gcov_95 g ∨ Fresh.BandWin2529Grand.gcov_96 g ∨ Fresh.BandWin2529Grand.gcov_97 g ∨ Fresh.BandWin2529Grand.gcov_98 g ∨ Fresh.BandWin2529Grand.gcov_99 g ∨ Fresh.BandWin2529Grand.gcov_100 g ∨ Fresh.BandWin2529Grand.gcov_101 g ∨ Fresh.BandWin2529Grand.gcov_102 g ∨ Fresh.BandWin2529Grand.gcov_103 g ∨ Fresh.BandWin2529Grand.gcov_104 g ∨ Fresh.BandWin2529Grand.gcov_105 g ∨ Fresh.BandWin2529Grand.gcov_106 g ∨ Fresh.BandWin2529Grand.gcov_107 g ∨ Fresh.BandWin2529Grand.gcov_108 g ∨ Fresh.BandWin2529Grand.gcov_109 g ∨ Fresh.BandWin2529Grand.gcov_110 g ∨ Fresh.BandWin2529Grand.gcov_111 g ∨ Fresh.BandWin2529Grand.gcov_112 g ∨ Fresh.BandWin2529Grand.gcov_113 g ∨ Fresh.BandWin2529Grand.gcov_114 g ∨ Fresh.BandWin2529Grand.gcov_115 g ∨ Fresh.BandWin2529Grand.gcov_116 g ∨ Fresh.BandWin2529Grand.gcov_117 g ∨ Fresh.BandWin2529Grand.gcov_118 g ∨ Fresh.BandWin2529Grand.gcov_119 g ∨ Fresh.BandWin2529Grand.gcov_120 g ∨ Fresh.BandWin2529Grand.gcov_121 g ∨ Fresh.BandWin2529Grand.gcov_122 g ∨ Fresh.BandWin2529Grand.gcov_123 g ∨ Fresh.BandWin2529Grand.gcov_124 g ∨ Fresh.BandWin2529Grand.gcov_125 g ∨ Fresh.BandWin2529Grand.gcov_126 g ∨ Fresh.BandWin2529Grand.gcov_127 g ∨ Fresh.BandWin2529Grand.gcov_128 g ∨ Fresh.BandWin2529Grand.gcov_129 g ∨ Fresh.BandWin2529Grand.gcov_130 g ∨ Fresh.BandWin2529Grand.gcov_131 g ∨ Fresh.BandWin2529Grand.gcov_132 g ∨ Fresh.BandWin2529Grand.gcov_133 g ∨ Fresh.BandWin2529Grand.gcov_134 g ∨ Fresh.BandWin2529Grand.gcov_135 g ∨ Fresh.BandWin2529Grand.gcov_136 g ∨ Fresh.BandWin2529Grand.gcov_137 g ∨ Fresh.BandWin2529Grand.gcov_138 g ∨ Fresh.BandWin2529Grand.gcov_139 g ∨ Fresh.BandWin2529Grand.gcov_140 g ∨ Fresh.BandWin2529Grand.gcov_141 g ∨ Fresh.BandWin2529Grand.gcov_142 g ∨ Fresh.BandWin2529Grand.gcov_143 g ∨ Fresh.BandWin2529Grand.gcov_144 g ∨ Fresh.BandWin2529Grand.gcov_145 g ∨ Fresh.BandWin2529Grand.gcov_146 g ∨ Fresh.BandWin2529Grand.gcov_147 g ∨ Fresh.BandWin2529Grand.gcov_148 g ∨ Fresh.BandWin2529Grand.gcov_149 g ∨ Fresh.BandWin2529Grand.gcov_150 g ∨ Fresh.BandWin2529Grand.gcov_151 g ∨ Fresh.BandWin2529Grand.gcov_152 g

/-- **The tranche's covering predicate**: the union of the two landed
slot theorems' covering hypotheses — the schema-1 bulk covering, the
main stratum's 153 chunks, or the resister stratum's 11 sub-Grands. -/
def Band2529Cover (g : Fin 7 → ℝ) : Prop :=
  Fresh.BandNoCarve.BandCompBoxes.BulkRowCover g ∨
    (Band2529MainCov g ∨ Fresh.BandWin2529RGrand2.subcovAll g)

set_option maxRecDepth 800000 in
/-- **The tranche instance**: at `g`-strength the union cover reads
directly onto the slot's conclusion — bulk rows take the left
disjunct, either window stratum gives `BandWindowType` through its
Grand totality. -/
theorem tranche_instance (g : Fin 7 → ℝ) (h : Band2529Cover g) :
    Fresh.BandNoCarve.BandCompBoxes.BulkRowCover g ∨
      Fresh.BandNoCarve.BandWindowType g := by
  rcases h with hrow | hmain | hR
  · exact Or.inl hrow
  · exact Or.inr (Fresh.BandWin2529Grand.bandWin2529_tranche g hmain)
  · exact Or.inr (Fresh.BandWin2529RGrand2.bandWin2529R_tranche g hR)

/-- **The `h2529` slot discharged**: instantiating the two landed slot
theorems given the band-wide covering (data-side, see the header).
From `BulkRowCover` the slot's left disjunct passes straight through
(the slot theorems' own handling); from either window stratum's piece
cover the slot's right disjunct is `BandWindowType`. -/
theorem h2529_discharge
    (hslotMain : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
        Band2529MainCov gs →
      Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
        Fresh.BandNoCarve.BandWindowType gs)
    (hslotR : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
      Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
        Fresh.BandWin2529RGrand2.subcovAll gs →
      Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
        Fresh.BandNoCarve.BandWindowType gs)
    (hcovering : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
        Band2529Cover gs)
    (gs : Fin 7 → ℝ) (hr : Fresh.BandNoCarve.BandRange gs)
    (hso : Fresh.BandNoCarve.BandSorted gs) (hb : 25 ≤ gs 6 ∧ gs 6 < 29) :
    Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
      Fresh.BandNoCarve.BandWindowType gs := by
  rcases hcovering gs hr hso hb with hrow | hmain | hR
  · exact Or.inl hrow
  · exact hslotMain gs hr hso hb (Or.inr hmain)
  · exact hslotR gs hr hso hb (Or.inr hR)

set_option maxRecDepth 800000 in
/-- **The slot discharged with the landed slot theorems
instantiated.** -/
theorem h2529_discharged
    (hcovering : ∀ gs : Fin 7 → ℝ, Fresh.BandNoCarve.BandRange gs →
      Fresh.BandNoCarve.BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 →
        Band2529Cover gs)
    (gs : Fin 7 → ℝ) (hr : Fresh.BandNoCarve.BandRange gs)
    (hso : Fresh.BandNoCarve.BandSorted gs) (hb : 25 ≤ gs 6 ∧ gs 6 < 29) :
    Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨
      Fresh.BandNoCarve.BandWindowType gs :=
  h2529_discharge Fresh.BandWin2529Grand.bandWin2529_slot
    Fresh.BandWin2529RGrand2.bandWin2529R_slot hcovering gs hr hso hb

#print axioms Fresh.Band2529Tranche.tranche_instance
#print axioms Fresh.Band2529Tranche.h2529_discharge
#print axioms Fresh.Band2529Tranche.h2529_discharged

end Fresh.Band2529Tranche
