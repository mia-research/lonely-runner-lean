Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 Y → V2 → X4 = 17/g4: report v1 (Claude, 2026-12-03)

Grade key: **[DRAFT]** = complete Lean proof script, not yet compiled or accepted (root compiles serially; the root reviewer reviews). **[DERIVED]** = exact hand derivation, not in Lean. **[L]** = root-accepted. Exact rationals only; scaled time R = 8t. No cascade, sweep, population, generator, point trial or compiler run. No internal background reviewer was run.

## Fix staging (root diagnostics)

- `ClaudeRoot1RollingDec3V2SelectV2.lean`: SelectV1 with the four `not_imp.mp` uses (V1 lines 41, 46, 50, 57) written `_root_.not_imp.mp`. The namespace `N8Review.ClaudeRoot1RollingV2Select` and all other text are unchanged.
- `ClaudeRoot1RollingDec3ComposeV3.lean`: root's ComposeV2 with its import changed to SelectV2. The namespace `N8Review.ClaudeRoot1RollingCompose` and the proofs are unchanged.
- SelectV1, ComposeV1 and ComposeV2 were not touched.

## Drift gate

1. **Item.** ACTUAL_REMAINING_WORK item 2. The task is the antecedent `X4Sel g → CascadeFixes (readings g) (17/g4/8)` inside `V2TailOK`, which ComposeV3's family theorem leaves unpaid.
2. **Actual state.** The cascade enters through `YEntry` (direct X5 or W; the Z entry has no slow return, [L] `rn_Z_entry_no_slow`). At Y, x1 is clear (`17g1 ≤ 7g5`) and x2 is active (`7g5 < 17g2`), so Y → V2 = 9/g2 ([L] `rn_Y_move_to_V2`). At V2 the selected step is V2 → X4 = 17/g4 under `X4Sel`:
   - `B4: 15g2 < 9g4 < 17g2`;
   - `B1 → 9g4 ≤ 17g1`;
   - `B6 → 81g4 ≤ 17g6`.

   The IsMove is [DRAFT] `rv_V2_move_to_X4` in SelectV2. B4 gives `5 ≤ g4 < 17/3`.
3. **Derived.** Clearance at X4 for every reader. The x3 face follows from the actual entry. The history of every possible blocker is derived, and so is the actual move X4 → 9/g1 when x1 freshly returns.
4. **Reused.** Accepted: `Root1Domain`, `YEntry`, `ratio_clear`, `ratio_phase`, `parent_move_of_latest_candidate`, `parent_step_eq_of_*`, `fixes_after_zero_moves`, `rn_fixes_of_step`, and the [L] PhaseV1 definitions `B1, B4, B6`. Pending: SelectV2 (`X4Sel, V1Sel, X6Sel, V2TailOK`) and ComposeV3 (`YTailOKN`, `rv_*_cascade_fixes*`). The consumer is the same Root1 family statement; physical and domain joins remain root's.
5. **Remainder.** Listed under NOT UNDERSTOOD.

Frame (rules 1–3): the isolation is located at the instant where the actual word stops. Only active readers enter the maximum, ties are non-strict, and frozen readings keep their windows. No budget, clock, density, coverage, cap or floor.

## Readers at X4 = 17/g4 (reading 17gi/g4) [DRAFT `ClaudeRoot1X4RollingDec3PhaseV1`]

| reader | status | source of the fact |
|---|---|---|
| x0 | clear, lap 0 | `6 ≤ 17 ≤ 35` |
| x2 | clear, lap 1 | `9g4 < 17g2` (x2's old exit at 9) and `17g2 ≤ 51 ≤ 15g4` |
| x3 | clear, lap 1 | `rx_x3_face : Root1Domain g → YEntry g → 7g5 < 17g2 → B4 g → 17g3 ≤ 15g4` (cases below) |
| x4 | clear, lap 2 | its reading is exactly 17 |
| x1 | blocked iff `X1W: 7g4 < 17g1 < 9g4` | lap 1, opening 9/g1 |
| x5 | blocked iff `X5W: 23g4 < 17g5 < 25g4` | lap 3, opening 25/g5 |
| x6 | blocked iff `X6Wa: 79g4 < 17g6 < 81g4` or `X6Wb: 87g4 < 17g6 < 89g4` | laps 10 and 11, openings 81/g6 and 89/g6 |

**x3 face by entry** [DRAFT `rx_x3_face`]:
- **Direct X5.** From `15g3 < 9g5`, `7g5 < 17g2` and `15g2 < 9g4`, chain `105g3 < 63g5 < 153g2 < (459/5)g4`. Hence `17g3 < (2601/175)g4 ≤ 15g4`.
- **W.** From `55g3 < 9g6 ≤ 234`, `17g3 < 3978/55 < 75 ≤ 15g4`.
- **Z.** Excluded: it would need both `49g5 > 375` and `49g5 < 357`.

**Lap bounds.**
- x6 has lap-9 lower face `73g4 ≤ 17g6`, because `g4 < 17/3`. Its reading stays at most 95 (`442 ≤ 475`).
- x5 is past lap 2 low (`g4 < g5`) and stays within lap 3 (`136 ≤ 155`).

**Boundary faces** (closed, clear): `17g1 = 9g4` (x1 at reading 9), `17g5 = 23g4`, `17g6 = 81g4`, `17g6 = 87g4`, and `17g3 = 15g4`.

## Theorems [DRAFT]

- `rx_X4_step_fixed : Root1Domain g → B4 g → 17g3 ≤ 15g4 → X4Clear g → step (readings g) (17/g4/8) = 17/g4/8`, where `X4Clear := ¬X1W ∧ ¬X5W ∧ ¬X6Wa ∧ ¬X6Wb`.
- `rx_X4_fixes : Root1Domain g → YEntry g → 7g5 < 17g2 → X4Sel g → X4Clear g → CascadeFixes (readings g) (17/g4/8)`.
  - **This discharges the X4 antecedent of `V2TailOK` on the exact subfamily `X4Clear`.** The hypotheses are inequalities in g only; there is no CascadeFixes premise.
  - x3 is not a premise.
- `rx_x1_fresh : Root1Domain g → X4Sel g → X1W g → 9g1 ≤ 7g2`. An active x1 at X4 is a fresh return: x1 was low at Y and at V2.
- `rx_x6a_notB6 : X4Sel g → X6Wa g → ¬B6 g`. x6 in its lap-10 window at X4 was not active at V2.
- `rx_X4_move_to_x1 : Root1Domain g → YEntry g → 7g5 < 17g2 → X4Sel g → X1W g → IsMove (readings g) (17/g4/8) (9/g1/8)` [DRAFT `ClaudeRoot1X4RollingDec3MoveV1`].
  - A fresh x1 has `g1 ≤ 7/3`, so its opening 9/g1 beats every other possible active opening: 25/g5 (`25g1 ≤ 175/3 < 63`), 81/g6 (`81g1 ≤ 189 < 225`) and 89/g6 (`89g1 ≤ 623/3 < 225`).
  - The step is therefore forced, independent of x5 and x6.
- `rx_X4_fixes_via_x1`: this continuation as a one-step prepend [DRAFT `ClaudeRoot1X4RollingDec3ComposeV1`].
- **Family form** [DRAFT ComposeV1]:
  - `V2TailOKX := (V1Sel → V1Clear) ∧ (X4Sel → X4Clear) ∧ (X6Sel → CascadeFixes … (81/g6/8))`.
  - `YTailOKX` is `YTailOKN` with `V2TailOKX` in place of `V2TailOK`.
  - `rx_tailN_of_X : Root1Domain g → YEntry g → YTailOKX g → YTailOKN g`.
  - `rx_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKX g) → CascadeFixes (readings g) (1/8)`.
  - The X4 clause is now an inequality condition, not a CascadeFixes wrapper. Conditional; not Root1 closure. No strictness is claimed.

## Rule 22: complement of `X4Clear` on the X4 branch

- **x1 fresh return.**
  - (i) Feature: `7g4 < 17g1 < 9g4` with `9g1 ≤ 7g2`.
  - (ii) Forcing: x1 sat below its lap-1 window at Y (`17g1 ≤ 7g5`) and at V2 (`9g1 ≤ 7g2`). The later instant 17/g4 > 9/g2 carries its reading into (7, 9).
  - (iii) Same lap-exit law. The actual step X4 → 9/g1 is [DRAFT]. **Landing at 9/g1 NOT UNDERSTOOD.** This V1 is reached by a fresh return at X4, and it is not the V1 of RollingV1Landing.
- **x5 on lap 3** (x1 not active).
  - (i) Feature: `23g4 < 17g5`. The upper bound `17g5 < 25g4` is automatic from `g5 < 17g2/7 < (51/35)g4` [DERIVED, not in Lean].
  - (ii) Forcing: x5 sat in its lap-2 clear zone at V2. The factor `17g2/(9g4) ∈ (1, 17/15)` carries its reading past 23.
  - (iii) Same law, opening 25/g5. **Selector against x6 NOT DERIVED.** The comparisons 25g6 vs 81g5 and 25g6 vs 89g5 depend on the point. **Landing NOT UNDERSTOOD.**
- **x6 on lap 10 or lap 11** (x1 not active).
  - (i) Feature: `X6Wa` or `X6Wb`. Lap 11 needs `87g4 < 17g6 ≤ 442`.
  - (ii) Forcing: under X4Sel, `X6Wa` needs x6 inactive at V2 (`rx_x6a_notB6`).
  - (iii) Same law, openings 81/g6 and 89/g6. **Landing NOT UNDERSTOOD.**

None of these is shown unreachable, and none is shown reachable. No point trials were used.

## NOT UNDERSTOOD (item 2, current)

1. Y → V2 → X4 → 9/g1: the landing after the fresh x1 return.
2. Y → V2 → X4 with x5 lap 3 and/or x6 lap 10 or 11 (x1 not active): the selector between them and the landing.
3. Y → V2 → 81/g6 (`X6Sel`): the landing is not derived.
4. Y → V2 → V1 with `¬V1Clear` (RollingV1): blockers x3, x4, x5 and x6 as recorded in RollingDec3ReportV1.
5. x1 returns at Y and `¬VClear1R`; x6 on lap 8 at Y and `¬UClear` (unchanged).

## Files

| file | namespace | theorems | status |
|---|---|---|---|
| `ClaudeRoot1RollingDec3V2SelectV2.lean` | `N8Review.ClaudeRoot1RollingV2Select` | 5 | fix, [DRAFT] |
| `ClaudeRoot1RollingDec3ComposeV3.lean` | `N8Review.ClaudeRoot1RollingCompose` | 5 | import fix, [DRAFT] |
| `ClaudeRoot1X4RollingDec3PhaseV1.lean` | `N8Review.ClaudeRoot1X4Phase` | 9 | new, [DRAFT]; imports SelectV2 |
| `ClaudeRoot1X4RollingDec3MoveV1.lean` | `N8Review.ClaudeRoot1X4Move` | 7 | new, [DRAFT] |
| `ClaudeRoot1X4RollingDec3ComposeV1.lean` | `N8Review.ClaudeRoot1X4Compose` | 4 | new, [DRAFT]; imports MoveV1 and ComposeV3 |
| `ClaudeRoot1X4RollingDec3CheckV1.py` | — | 16 rows | exact Fraction check; owed: root run |

Every theorem has `#print axioms`. Owed: root's serial compile, starting with SelectV2 and ComposeV3; the root reviewer's frame and source review; and the root run of the check script. No saved-cell, coverage or count claim is made. The physical join is consumer work.
