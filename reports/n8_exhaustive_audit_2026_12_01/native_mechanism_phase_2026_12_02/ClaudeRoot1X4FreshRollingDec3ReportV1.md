Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 Y → V2 → X4 → V1f = 9/g1 (fresh x1): report v1 (Claude, 2026-12-03)

Grade key: **[DRAFT]** = complete Lean proof script, not compiled or accepted (root compiles serially; the root reviewer reviews). **[DERIVED]** = exact hand derivation, not in Lean. **[L]** = root-accepted. Exact rationals; scaled time R = 8t. No vectors, point trials, sweeps, populations, cascade/certifier/generator runs, compiler or LSP. No internal background reviewer.

## Drift gate

1. **Item.** ACTUAL_REMAINING_WORK item 2. The open branch is Y → V2 → X4 → 9/g1, the fresh x1 return. Its landing was NOT UNDERSTOOD in X4 ReportV1.
2. **Actual state.**
   - Entry is `YEntry`; the Z entry is excluded, [L].
   - x1 is clear at Y (`17g1 ≤ 7g5`) and x2 is active at Y (`7g5 < 17g2`), giving Y → V2 [L].
   - `X4Sel` gives V2 → X4 = 17/g4 [L, CommonV12].
   - `X1W: 7g4 < 17g1 < 9g4` gives X4 → V1f = 9/g1 [L `rx_X4_move_to_x1`].
   - Fresh history: `9g1 ≤ 7g2` [L `rx_x1_fresh`].
3. **Derived.** Clearance of every reader at V1f from this history. That gives the exact fixed subfamily `V1fClear`, the forced selector comparisons among the surviving blockers, and the discharge of the X4 antecedent of `V2TailOK` on `X4TailF`.
4. **Reused.** [L]: `Root1Domain`, `YEntry`, `B4`, `X1W`, `X4Clear`, `X4Sel`, `rx_x1_fresh`, `rx_X4_move_to_x1`, `rx_X4_fixes`, `ratio_clear`, `ratio_phase`, `parent_step_eq_of_*`, `rn_fixes_of_step`, `fixes_after_zero_moves`, and ComposeV3 (`YTailOKN`, `V2TailOK`, `rv_*`).
   - The old RollingV1Landing bound `g1 > 343/153` is **not** used. It belongs to a different history: recapture at V2.
   - The consumer is the same Root1 family statement. Physical and domain joins are root's, at their own scope.
5. **Remainder.** Listed under NOT UNDERSTOOD.

Frame: the isolation is the instant where the actual word stops. Only active readers enter the maximum, ties are non-strict, and frozen readings keep their windows. No clock, density, coverage, budget, cap or floor.

## Bounds from the actual history [DRAFT `rf_g1_bounds`; DERIVED where marked]

- `35/17 < g1 ≤ 7/3`. The lower bound comes from `7g4 ≥ 35` with X1W; the upper from `9g1 ≤ 7g2 ≤ 21`.
- `g2 < (51/35)g1` [DERIVED]. It comes from `15g2 < 9g4` and `7g4 < 17g1`, giving `105g2 < 63g4 < 153g1`.

## Readers at V1f = 9/g1 (reading 9gi/g1)

| reader | reading range (derived) | status | Lean |
|---|---|---|---|
| x0 | 9/g1 ∈ [27/7, 153/35) | clear, lap 0 | `rf_clear_core` |
| x1 | 9 | clear, lap 1 | `rf_clear_core` |
| x2 | [81/7, 459/35) | clear, lap 1 | `rf_clear_core` (`105g2 < 153g1`) |
| x4 | (17, 153/7) | **clear automatically**, lap 2 | `rf_clear_core` (`17g1 < 9g4`, `63g4 < 153g1`) |
| x3 | > 15 always (`15g1 ≤ 35 < 36 ≤ 9g3`), < 23 | blocked iff `9g3 < 17g1` (lap 2, opening 17/g3) | `rf_x3_clear`, `rf_x3_phase` |
| x5 | ≥ 25 (`25g1 ≤ 175/3 < 63`), < 23409/735 < 33 | blocked iff `31g1 < 9g5` (lap 4, opening 33/g5) | `rf_x5_clear`, `rf_x5_phase` |
| x6 | > 95 (`95g1 ≤ 665/3 < 225`), < 119 (`234 < 119·35/17`) | blocked iff `9g6 < 97g1` (lap 12, 97/g6), `F6b: 103g1 < 9g6 < 105g1` (lap 13, 105/g6), or `F6c: 111g1 < 9g6 < 113g1` (lap 14, 113/g6) | `rf_x6_clear`, `rf_x6a_phase` |

Closed faces, all clear: `9g3 = 17g1`, `9g5 = 31g1`, `9g6 = 97g1`, and `9g6 ∈ {103g1, 105g1, 111g1, 113g1}`.

**Checked first: paid or unreachable** [DERIVED]:
- **x4.** Its return window at V1f is excluded on the whole branch. The reading is pinned to (17, 153/7) by X1W itself. This is not a gap.
- **x3.** Its lap-1 face is excluded (reading > 15). Only the lap-2 window survives, and only when `36/17 < g1` and `27g3 < 119`. On this branch the x3 face at X4 (`17g3 ≤ 15g4` [L]) together with `g4 < 17g1/7` gives only `g3 < 15g1/7`. That does not exclude the window, so it is not shown unreachable.
- **x5 and x6.** The derived bounds leave each window's parameter interval nonempty. That is no reachability claim either way.

## Theorems [DRAFT]

`ClaudeRoot1X4FreshRollingDec3PhaseV1.lean` (namespace `N8Review.ClaudeRoot1X4FreshPhase`, 11 theorems):
- `rf_step_fixed : Root1Domain g → B4 g → X1W g → 9g1 ≤ 7g2 → V1fClear g → step (readings g) (9/g1/8) = 9/g1/8`, where `V1fClear := 17g1 ≤ 9g3 ∧ 9g5 ≤ 31g1 ∧ 97g1 ≤ 9g6 ∧ ¬F6b ∧ ¬F6c`.
- Selector facts valid on all Root1:
  - `rf_x5_over_x6a : 97g5 < 33g6` (x5's opening 33/g5 beats x6's lap-12 opening 97/g6);
  - `rf_x3_over_x6c : 17g6 < 113g3` (x3's 17/g3 beats x6's lap-14 113/g6).

`ClaudeRoot1X4FreshRollingDec3ComposeV1.lean` (namespace `N8Review.ClaudeRoot1X4FreshCompose`, 5 theorems; imports FreshPhaseV1 and the [L] ComposeV3):
- `rf_X4_fixes_fresh : Root1Domain g → YEntry g → 7g5 < 17g2 → X4Sel g → X1W g → V1fClear g → CascadeFixes (readings g) (17/g4/8)`. **The fresh-return landing is resolved on the exact subfamily `V1fClear`**, with no CascadeFixes premise.
- `X4TailF := (¬X1W → X4Clear) ∧ (X1W → V1fClear)`.
- `rf_X4_fixes_all : Root1Domain g → YEntry g → 7g5 < 17g2 → X4Sel g → X4TailF g → CascadeFixes (readings g) (17/g4/8)`. **This discharges the X4 antecedent of `V2TailOK` on `X4TailF`**, which consists of inequalities in g only.
- `rf_tailN_of_F`, `rf_residual_cascade_fixes` and `rf_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKF g) → CascadeFixes (readings g) (1/8)`. `YTailOKF` carries `X4Sel → X4TailF`.
  - Conditional; not Root1 closure. No strictness is claimed.

Script: `ClaudeRoot1X4FreshRollingDec3CheckV1.py`, 17 exact rows. The "window not excluded" rows are interval-nonemptiness checks, not reachability claims. Owed: a root run.

## Selector at V1f when it is not clear [DERIVED; NOT UNDERSTOOD beyond this]

The active candidates are x3 (17/g3), x5 (33/g5) and x6 (one of 97/g6, 105/g6, 113/g6; the windows are disjoint).
- **Forced on all Root1:** 33/g5 > 97/g6, and 17/g3 > 113/g6 [DRAFT].
- **Point-dependent:**
  - 17/g3 vs 33/g5 (17g5 vs 33g3);
  - 17/g3 vs 97/g6 (97g3 vs 17g6, with `97g3 < 97·119/27` when x3 is active);
  - 17/g3 vs 105/g6;
  - 33/g5 vs 105/g6;
  - 33/g5 vs 113/g6.

The selected continuation is therefore not yet determined family-wide, and no move theorem out of V1f is staged.

## Rule 22: complement of `V1fClear` on this branch

- **x3 lap 2.**
  - (i) Feature: `9g3 < 17g1` (so `g1 > 36/17`, `g3 < 119/27`).
  - (ii) Forcing: x3 was in its lap-1 clear zone at X4 (`17g3 ≤ 15g4`). The later instant 9/g1 > 17/g4 (`17g1 < 9g4`) carries its reading past 15. It stays in the window only if it has not yet passed 17.
  - (iii) Same lap-exit law, opening 17/g3.
- **x5 lap 4.**
  - (i) Feature: `31g1 < 9g5`. The top `9g5 < 33g1` is automatic.
  - (ii) Forcing: x5 was in lap 2 or lap 3 at X4. The same later instant carries it into (31, 33).
  - (iii) Same law, opening 33/g5.
- **x6 laps 12, 13, 14.**
  - (i) Features: `9g6 < 97g1` (needs `g1 > 225/97`), F6b, F6c (F6c needs `g1 < 234/111`).
  - (ii) Forcing: the same scaling.
  - (iii) Same law, openings 97/g6, 105/g6 and 113/g6.

## NOT UNDERSTOOD (item 2, current)

1. V1f with `¬V1fClear`: the selector among x3, x5 and x6 is only partly forced (above), and no landing is derived.
2. Y → V2 → X4 with x1 inactive and x5 lap 3 or x6 lap 10/11: the selector and landing (unchanged).
3. Y → V2 → 81/g6 (`X6Sel`): the landing.
4. Y → V2 → V1 (recapture) with `¬V1Clear` (RollingV1).
5. x1 returns at Y with `¬VClear1R`; x6 on lap 8 at Y with `¬UClear` (unchanged).

No isolation failure is asserted.

## Owed

- Root serial compile, in order: `ClaudeRoot1X4FreshRollingDec3PhaseV1.lean` (11 theorems), then `ClaudeRoot1X4FreshRollingDec3ComposeV1.lean` (5). Every theorem has `#print axioms`.
- Root run of the check script.
- The root reviewer's math and frame review.

No saved-cell, coverage or count claim is made.
