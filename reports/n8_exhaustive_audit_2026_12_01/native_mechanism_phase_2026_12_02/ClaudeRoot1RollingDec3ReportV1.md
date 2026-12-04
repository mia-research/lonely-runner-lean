Rules: 1, 6, 8, 9, 13, 16, 18, 20, 22.

# Root1 slow return Y → V2 → V1: report v1 (Claude, 2026-12-03, task RW2-ROOT1-RETURNS)

Grade key: **[DRAFT]** = complete Lean proof script, submitted and frozen, **not yet accepted** (root compiles serially; the root reviewer reviews). **[DERIVED]** = exact hand derivation, not in Lean. Exact rationals only; scaled time R = 8t. No cascade, sweep, population, generator or compiler run. The proof-review subagent launched in the drafting turn was stopped at the print-mode wait ceiling and **returned no result; no review of these modules is claimed**.

## Drift gate (CASCADE_GOAL_DRAFT_v2)

1. **Item.** ACTUAL_REMAINING_WORK item 2, the open set `ReachesX ∧ ¬XClear ∧ YEntry ∧ ¬YTailOKR` on the direct-X5 and W entries (the Z entry and the x3 face are paid, [L] ReachabilityV2).
2. **Actual state.** The cascade is at Y = 17/g5 with x1 clear at Y (`17g1 ≤ 7g5`) and x2 blocked at Y (`7g5 < 17g2`); the accepted move `rn_Y_move_to_V2` takes it to V2 = 9/g2.
3. **Derived.** The phases at V2, the actual selector among the active readers at V2, the IsMove V2 → V1 = 9/g1 when x1 is the latest opening, and the clearance at that new V1. That V1 is reached through x1's **recapture at V2**, not a return at Y.
4. **Paid reuse and consumer.** Reused: the accepted `rn_Y_move_to_*`, `rn_Y_step_fixed`, `rn_W_step_fixed`, `rn_U_step_fixed`, `rn_V1_step_fixed` (Y-return branch only), `rn_X_selector`, `rn_prefix_to_X`, `root1_cascade_fixes`, `rn_slow_x3_face` at d = g2 only, `ratio_clear`, `ratio_phase`, `parent_move_of_latest_candidate` and `parent_step_eq_of_*`. The consumer is the same Root1 family statement as accepted `rn_root1_cascade_fixes_ext_R`. Physical and domain joins remain root's.
5. **Remainder.** Listed under NOT UNDERSTOOD.

Frame (rules 1–3): the isolation is located at the instant where the actual word stops (`CascadeFixes`). Each step is the latest opening among readers actually in the way, and frozen readings keep their windows. No budget, cap, rate or floor.

## History discipline (owner instruction)

On Y → V2, x1 was **clear at Y**. The new V1 therefore does not use:
- the accepted `rn_V1_step_fixed`, which assumes `7g5 < 17g1`;
- `rn_slow_x3_face` at d = g1, whose hypothesis is a return at Y.

The only history used at the new V1 is:
- `h1c : 17g1 ≤ 7g5` (x1 clear at Y);
- `h2 : 7g5 < 17g2` (x2 returns at Y);
- `B1 : 7g2 < 9g1 ∧ g1 < g2` (x1 recaptured at V2);
- the V2 selector's own comparisons.

The x3 face at V2 is the accepted `rn_slow_x3_face` at d = g2, whose hypothesis `7g5 < 17g2` holds on this path.

## Modules (submitted, frozen; SHA in ACTIVE_WORKFLOW) [DRAFT]

| file | namespace | decls | interface |
|---|---|---|---|
| `ClaudeRoot1RollingDec3V2PhaseV1.lean` | `N8Review.ClaudeRoot1RollingV2Phase` | 11 | `B1, B4, B6`; V2 clear core; x1/x4/x6 clear, phase, band-of-way; `rv_V2_step_fixed` |
| `ClaudeRoot1RollingDec3V1LandingV1.lean` | `N8Review.ClaudeRoot1RollingV1Landing` | 9 | `W3, W4a, W4b, W5, W6a–d, V1Clear`; per-reader clearance; `rv_V1_step_fixed`; history lemmas |
| `ClaudeRoot1RollingDec3V2SelectV1.lean` | `N8Review.ClaudeRoot1RollingV2Select` | 5 | `V1Sel, X4Sel, X6Sel`; `rv_V2_selector`; three IsMove theorems; `V2TailOK`; `rv_fixes_from_V2` |
| `ClaudeRoot1RollingDec3ComposeV1.lean` | `N8Review.ClaudeRoot1RollingCompose` | 5 | `YTailOKN`; Y/X composition; residual and Root1 family theorems; `rv_tailN_of_R` |
| `ClaudeRoot1RollingDec3CheckV1.py` | — | 23 rows | exact Fraction check of every numeric constant; owed: root run |

Import chain: ReachabilityV2 → V2Phase → V1Landing → V2Select → Compose. There are 30 `#print axioms` lines, one per theorem.

## V2 = 9/g2: phases [DRAFT `rv_V2_*`]

Hypotheses: `Root1Domain g`, `h2 : 7g5 < 17g2` (so `g2 > 49/17`) and `h3f : 9g3 ≤ 15g2`. The reading of xi at V2 is 9gi/g2.

| reader | status at V2 | lap / opening |
|---|---|---|
| x0, x2, x3, x5 | clear | laps 0, 1, 1, 2 |
| x1 | blocked iff `B1: 7g2 < 9g1 ∧ g1 < g2` | lap 1, opening 9/g1 |
| x4 | blocked iff `B4: 15g2 < 9g4 < 17g2` | lap 2, opening 17/g4 |
| x6 | blocked iff `B6: 79g2 < 9g6 < 81g2` | lap 10, opening 81/g6 |

Boundary faces:
- `g1 = g2` puts x1's reading at exactly 9, which is clear (closed face, `rv_V2_x1_clear`).
- x4's reading is ≥ 15 on all of Root1 (`9g4 ≥ 45 ≥ 15g2`). It equals 15 only at `g4 = 5 ∧ g2 = 3`, and that point is clear.
- x6's reading is < 87 (`234 < 87·49/17`).

## Actual selector at V2 [DRAFT `rv_V2_selector`, `rv_V2_move_to_*`]

Only active readers enter, and ties are kept as non-strict comparisons:
- `V1Sel : B1 ∧ (B4 → 17g1 ≤ 9g4) ∧ (B6 → 9g1 ≤ g6)` → IsMove to V1 = 9/g1.
- `X4Sel : B4 ∧ (B1 → 9g4 ≤ 17g1) ∧ (B6 → 81g4 ≤ 17g6)` → IsMove to 17/g4.
- `X6Sel : B6 ∧ (B1 → g6 ≤ 9g1) ∧ (B4 → 17g6 ≤ 81g4)` → IsMove to 81/g6.
- If none of B1, B4, B6 holds, V2 is fixed (`rv_V2_step_fixed`).

`rv_V2_selector`: whenever some candidate is active, one of the three selectors holds. In the two cyclic cases the missing comparison is derived linearly (`17g6 < 153g1 ≤ 81g4`, `17g6 < 81g4 < 153g1`). At a tie of openings, the two selected instants coincide.

## The new V1 = 9/g1 (x1 recaptured at V2) [DRAFT `rv_V1_*`]

Derived bound: `153g1 > 343` (from `9g1 > 7g2 > 343/17`). The reading of xi at V1 is 9gi/g1.

**Clear on the whole branch:** x0 (lap 0), x1 (lap 1), and x2 (lap 1; `63g2 < 81g1`).

**Possible blockers**, with their openings [DERIVED from (8z+1)/d] and the forcing facts:

| reader | window at V1 | opening | forcing / range |
|---|---|---|---|
| x3 | `W3: 15g1 < 9g3 < 17g1` | 17/g3 | lower lap-1 face `9g1 ≤ 9g3` always holds; lap-2 top `9g3 ≤ 23g1` always holds |
| x4 | `W4a: 15g1 < 9g4 < 17g1` | 17/g4 | under the V1 selector it forces `g4 = 5 ∧ g2 = 3` (`rv_V1_x4a_tie`) |
| x4 | `W4b: 23g1 < 9g4 < 25g1` | 25/g4 | forces `17g2 < 9g4` and `23g1 < 54` (`rv_V1_x4b_high`); `9g4 < 25g1` always holds |
| x5 | `W5: 23g1 < 9g5 < 25g1` | 25/g5 | `9g5 ≥ (153/7)g1 > 17g1` from h1c; `9g5 < (1377/49)g1 < 31g1` from h2 and B1 |
| x6 | `W6a–d`: (79,81), (87,89), (95,97), (103,105) times g1 | 81, 89, 97, 105 over g6 | reading in (75, 105): `234 < 105·343/153`; W6a under the V1 selector forces `9g6 ≤ 79g2` (`rv_V1_x6a_low`) |

`rv_V1_step_fixed : Root1Domain g → 7g5 < 17g2 → 17g1 ≤ 7g5 → B1 g → V1Clear g → step (readings g) (9/g1/8) = 9/g1/8`, where `V1Clear` = none of W3, W4a, W4b, W5, W6a–d.

## Composition [DRAFT]

- `V2TailOK g := (V1Sel g → V1Clear g) ∧ (X4Sel g → CascadeFixes (readings g) (17/g4/8)) ∧ (X6Sel g → CascadeFixes (readings g) (81/g6/8))`.
- `rv_fixes_from_V2 : Root1Domain g → 17g1 ≤ 7g5 → 7g5 < 17g2 → 9g3 ≤ 15g2 → V2TailOK g → CascadeFixes (readings g) (9/g2/8)`.
- `YTailOKN g := (7g5 < 17g1 → VClear1R g) ∧ (17g1 ≤ 7g5 → 7g5 < 17g2 → V2TailOK g) ∧ (17g2 ≤ 7g5 → 63g5 < 17g6 → UClear g)`.
- `rv_residual_cascade_fixes : Root1Domain g → ReachesX g → ¬XClear g → (YEntry g → YTailOKN g) → CascadeFixes (readings g) (1/8)`.
- `rv_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKN g) → CascadeFixes (readings g) (1/8)`.
- `rv_tailN_of_R : YTailOKR g → YTailOKN g`.

**Scope of the containment.** `rv_tailN_of_R` proves only that the accepted tail condition implies the new one. That is **non-strict** containment of hypotheses. No exact domain argument has been given that the new hypothesis holds anywhere the old one fails, so **no strict extension is claimed**.

**Documentation defect in a frozen file:** the module comment of `ClaudeRoot1RollingDec3ComposeV1.lean` says "strictly contains". That comment overstates. The theorem statements are unaffected. A comment-only successor is not written unless root asks for one.

What is newly covered, as a conditional statement:
- Take the actual branch Y → V2 with x1 recaptured at V2 and selected (`V1Sel`) and `V1Clear` holding.
- On that branch the word stops at the new V1.
- The accepted `YTailOKR` V2 clause (`VClear2R`) excludes `B1`, so the accepted theorems say nothing on this branch.

The `V1Clear`, `X4Sel → CascadeFixes …` and `X6Sel → CascadeFixes …` premises are **unpaid applicability conditions**. The last two are continuation hypotheses, not derived landings. None of this is Root1 closure.

## Rule 22: exceptions

- **x1 tie at V2 (`g1 = g2`).**
  - (i) Feature: the reading is exactly 9.
  - (ii) Forcing: the closed lap-1 face.
  - (iii) Same mechanism as the x1 tie in accepted VClear2. It is clear, so V1 is not entered.
- **x4 lap 2 at the new V1.**
  - (i) Feature: this happens only at `g4 = 5 ∧ g2 = 3`, with `g1 > 45/17`.
  - (ii) Forcing: if x4 was blocked at V2, the selector puts it past 17 at V1. If it was clear above, `9g4 ≥ 17g2 > 17g1`. The only remaining case is the closed V2 face `9g4 = 15g2`.
  - (iii) Same lap-exit law; this is a boundary-face exception. [DRAFT `rv_V1_x4a_tie`]
- **x4 lap 3 at the new V1.**
  - (i) Feature: `23g1 < 9g4`.
  - (ii) Forcing: x4 had already left lap 2 at V2 (`17g2 < 9g4`). The factor g2/g1 < 9/7 carries its reading past 23 when `g1 < 54/23`.
  - (iii) Same lap-exit law. A new setter candidate, opening 25/g4. [DRAFT `rv_V1_x4b_high`]
- **x5 lap 3 at the new V1.**
  - (i) Feature: `23g1 < 9g5 < 25g1`.
  - (ii) Forcing: x5 sat in its lap-2 clear zone at Y and V2. The factor g2/g1 can carry its reading into (23, 25).
  - (iii) Same law. A new setter candidate, opening 25/g5. NOT UNDERSTOOD beyond this.
- **x6 in a lap 10–13 window at the new V1.**
  - (i) Feature: the windows listed above.
  - (ii) Forcing: the same scaling. Lap 10 under the V1 selector needs x6 below lap 10 at V2.
  - (iii) Same law.
- **x3 lap 2 at the new V1.**
  - (i) Feature: `15g1 < 9g3 < 17g1`.
  - (ii) Forcing: the accepted x3 face at V2 is `9g3 ≤ 15g2`, and that face does not transfer to g1 (no return at Y for x1).
  - (iii) Same law, opening 17/g3. On the direct entry, `15g3 < 9g5 < (1377/49)g1` gives `9g3 < (12393/735)g1 < 17g1`, so x3 cannot be past lap 2 there [DERIVED, not in Lean].

## NOT UNDERSTOOD (exact)

The open set is `ReachesX ∧ ¬XClear ∧ YEntry ∧ ¬YTailOKN`, on the direct-X5 and W entries. Its branches:

1. **x1 returns at Y and `¬VClear1R`** (unchanged). Next blockers: x4 lap 2 (17/g4) or x6 lap 10 (81/g6).
2. **Y → V2 → V1 with `¬V1Clear`.** Next blockers as in the V1 table: x3 (17/g3), x4 (17/g4 only at `g4 = 5 ∧ g2 = 3`; 25/g4), x5 (25/g5), x6 (81, 89, 97, 105 over g6). Their selector and landing are not derived.
3. **Y → V2 → 17/g4 (`X4Sel`).** The landing at 17/g4 is not derived.
4. **Y → V2 → 81/g6 (`X6Sel`).** The landing at 81/g6 is not derived.
5. **x6 on lap 8 at Y and `¬UClear`** (unchanged). Which entries reach it is not understood.

No isolation failure is asserted. The remaining premises are explicit hypotheses; none is hidden.

## Scope

- No saved-cell membership, coverage or count (band worker). Item 1 belongs to the h1 worker.
- No counting bridge. No point, vector or sample was used.
- Owed: root compile and axiom prints for the four modules; root run of `ClaudeRoot1RollingDec3CheckV1.py`; root reviewer's frame and source review.
- Possible deprecation warning: `not_imp` in `rv_V2_selector` is a deprecated alias of `Classical.not_imp` in the pinned Mathlib. It is a warning, not an error.
