Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 tails pruned by the actual prefix ReachesX: report v1 (Claude, 2026-12-03/04)

Grade key: **[DRAFT]** = complete Lean proof script, not compiled or accepted (root compiles serially; the root reviewer reviews). **[DERIVED]** = exact hand derivation, not in Lean. **[L]** = root-accepted. Exact rationals; scaled time R = 8t. No vectors, point trials, sweeps, populations, cascade/certifier/generator runs, compiler or LSP. No internal background reviewer.

## Drift gate

1. **Item.** ACTUAL_REMAINING_WORK item 2: the chain ReachesX → ¬XClear → YEntry → tail. The previous tail analyses (RollingDec3, X4RollingDec3, X4FreshRollingDec3) used Root1Domain + YEntry and the local landing history only. They did not use the full prefix. That was an over-approximation; this report corrects it.
2. **Actual prefix** [L, HandoverV1]: `ReachesX g := 7 < g5 ∧ AReached g ∧ route`, with `AReached g := E ∨ F`, where E is `7g5 < 9g4` and F is `31g5 < 9g6 ∧ 9g6 < 33g5 ∧ 7g6 < 33g4`.
3. **Derived.** Rule 22, unreachable first: every current tail window was checked against E and F before being called a gap. Four windows are pruned on every actual branch and X5W is pruned on E only, and the pruned tail is shown equivalent to `YTailOKF` under ReachesX.
4. **Reused.** [L]: `Root1Domain`, `ReachesX`, `AReached`, `XClear`, `YEntry`, `B1`, `B4`, `V1Sel`, `X4Sel`, `X6Sel`, `W*`, `V1Clear`, `rv_V1_x4a_tie`, `X1W`, `X5W`, `X6Wa`, `X6Wb`, `X4Clear`, `VClear1R`, `UClear`. Frozen and awaiting root: `F6b`, `F6c`, `V1fClear`, `X4TailF`, `V2TailOKF`, `YTailOKF`, `rf_root1_cascade_fixes_ext`.
5. **Remainder.** Listed under NOT UNDERSTOOD.

This is frame pruning: no new gap, no new type, no conditional wrapper as the goal. No clock, density, coverage, budget, cap or floor.

## Pruned windows [DRAFT, `ClaudeRoot1HistoryPruneDec3V1.lean`]

| window | where | lemma | E branch (`7g5 < 9g4`, `g5 > 7`) | F branch (`31g5 < 9g6 < 33g5`, `7g6 < 33g4`) |
|---|---|---|---|---|
| (base) | all | `hp_g4_gt5 : 5 < g4` | `9g4 > 49` | `33g4 > 7g6 ≥ 175` |
| x6 lap 14, F6c (113/g6) | fresh V1f, under X1W | `hp_fresh_no_F6c` | `g1 > 343/153`, so `111g1 > 38073/153 > 234 ≥ 9g6` | `49g6 < 231g4 < 561g1`; F6c would give `5439g1 < 441g6 < 5049g1` |
| x5 lap 4 (33/g5) | fresh V1f, under X1W | `hp_fresh_x5 : 9g5 ≤ 31g1` | `49g5 < 63g4 < 153g1`, and `153/49 < 31/9` | `31g1 < 9g5` would give `961g1 < 279g5 < 81g6`; with `49g6 < 561g1`, this gives `47089g1 < 3969g6 < 45441g1` |
| x6 lap 11, X6Wb (89/g6) | X4 | `hp_no_X6Wb` | `87g4 > 87·49/9 > 442 ≥ 17g6` | `609g4 < 119g6 < 561g4` |
| x5 lap 3, X5W (25/g5) | X4, E branch only | `hp_E_no_X5W` | `161g4 < 119g5 < 153g4` | not pruned (below) |
| x4 lap 2, W4a | recapture V1, under V1Sel | `hp_recap_no_W4a` | its only point is `g4 = 5` [L `rv_V1_x4a_tie`]; this contradicts `5 < g4` | same |

Root's F6c derivation is confirmed coefficient by coefficient: 9·561 = 5049 < 5439 = 111·49.

Also [DRAFT `hp_fresh_E_g1`]: on E with X1W, `343 < 153g1`. **The old g1 bound returns on the E entry only, not uniformly.** The F branch gives no such lower bound from these hypotheses.

## Composition [DRAFT, `ClaudeRoot1HistoryPruneDec3ComposeV1.lean`]

The pruned tail drops the four universally excluded windows; the separate E-only X5W exclusion is also proved:
- `X4TailP := (¬X1W → ¬X5W ∧ ¬X6Wa) ∧ (X1W → 17g1 ≤ 9g3 ∧ 97g1 ≤ 9g6 ∧ ¬F6b)`;
- `V1ClearP := V1Clear` without `¬W4a`;
- `V2TailOKP` and `YTailOKP` have the same shape as `V2TailOKF` and `YTailOKF`.

Theorems:
- `hp_tailF_of_P : Root1Domain g → ReachesX g → YTailOKP g → YTailOKF g`.
- `hp_tailP_of_F : YTailOKF g → YTailOKP g`. This needs no hypothesis. On the actual branch the two tails are therefore equivalent: the dropped windows were never live.
- `hp_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKP g) → CascadeFixes (readings g) (1/8)`.

This is conditional and is not Root1 closure. No strictness is claimed beyond the stated equivalence.

## Surviving complement (rule 22)

For each survivor, the actual A/G route, the X5/Z/W entry, and the Y/V2/X4 selected conditions were checked against the window. Interval-nonemptiness rows are in the script. They are not reachability claims.

**Fresh V1f = 9/g1** (Y → V2 → X4 → V1f):
- **x3 lap 2** (`9g3 < 17g1`, opening 17/g3).
  - (i) Feature: `g1 > 36/17`, `g3 < 119/27`.
  - (ii) Forcing: x3 was clear at X4 (`17g3 ≤ 15g4`). The later instant 9/g1 carries its reading into (15, 17). Neither E nor F involves g3 except through `g4`, and `g3 < 15g1/7` does not exclude the window.
  - (iii) Same lap-exit law as before.
- **x6 lap 12** (`9g6 < 97g1`, opening 97/g6).
  - (i) Feature: `g1 > 225/97`. On E, `max(343/153, 225/97) < 7/3`.
  - (ii) Forcing: a slow x6 relative to g1. F bounds 9g6 only from above relative to g1 (`49g6 < 561g1`), so it cannot exclude a lower window.
  - (iii) Same law.
- **x6 lap 13, F6b** (`103g1 < 9g6 < 105g1`). Narrow on both branches.
  - On F, `9g6 < (5049/49)g1`, and 5047 = 103·49, so the window is `(103g1, (5049/49)g1)`.
  - On E, `343/153 < g1 < 234/103`.
  - Not assumed impossible.
  - (i) and (ii): the F6c argument with the constant one lap lower.
  - (iii) Same law.

**X4 = 17/g4** (x1 inactive, `¬X1W`):
- **x5 lap 3, X5W, F branch only.**
  - (i) Feature: `23g4 < 17g5`.
  - (ii) Forcing: F gives `217g5 < 63g6 < 297g4`, hence `17g5 < (5049/217)g4 `. The window is narrow, `(23g4, (5049/217)g4)`.
  - (iii) Same law, opening 25/g5.
  - On E it is pruned.
- **x6 lap 10, X6Wa.**
  - (i) Feature: `79g4 < 17g6 < 81g4`.
  - (ii) Forcing on E: `49/9 < g4 < 442/79`. On F: `17g6 < (561/7)g4 `, so only the lower part of the window remains.
  - (iii) Same law.

**Recapture V1** (V1Sel): W3, W4b, W5 and W6a–d are not pruned by E or F as derived here. Their features and forcing are as in RollingV1 ReportV1. This report adds no new examination of them beyond the base `5 < g4`, which does not reach them.

**Unchanged:** the X6Sel landing; `¬VClear1R`; `¬UClear`.

## NOT UNDERSTOOD (item 2, current)

1. Fresh V1f with x3 lap 2, x6 lap 12 or F6b active: the selector is only partly forced, and no landing is derived. F6c and x5 lap 4 are no longer candidates, so the selector question is narrower. Only `17/g3`, `97/g6` and `105/g6` remain.
2. X4 with x1 inactive: X6Wa on both branches, and X5W on F only. Selector and landing not derived.
3. Recapture V1 not `V1ClearP`.
4. V2 → 81/g6 (X6Sel): landing.
5. `¬VClear1R` at Y, and `¬UClear` at Y.

No isolation failure is asserted.

## Owed

- Root serial compile, in order: `ClaudeRoot1HistoryPruneDec3V1.lean` (7 theorems), then `ClaudeRoot1HistoryPruneDec3ComposeV1.lean` (5 theorems). These come after the frozen FreshPhaseV1 and FreshComposeV1 that they import. Every theorem has `#print axioms`.
- Root run of `ClaudeRoot1HistoryPruneDec3CheckV1.py` (19 rows).
- Root math and frame review.

No saved-cell, coverage or count claim is made.

Root correction: use FreshPhaseV2 (doc-only exact rational) / FreshComposeV2 and HistoryPruneV2 / PruneComposeV2 (import-only successors), preserving mathematical namespaces and statements. Prior drafts remain unchanged. Four global exclusions plus one E-only exclusion; no claim every surviving window has been proved reachable.
