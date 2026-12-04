Rules: 1, 3, 7, 8, 9, 13, 15, 16, 18, 22.

# Root1 complement: x3 handover, report v2 (Claude, 2026-12-03)

v2 supersedes v1's wording only; v1 is kept unchanged. Following the rules-auditor's rule 18 findings, each draft claim now carries a grade. Grade key: **[DRAFT-L]** means a Lean statement written with a complete proof script but **not compiled**. Root owns the compiler, no acceptance is claimed, and the item becomes [L] only if root accepts it. **[DERIVED]** means exact hand derivation, not in Lean. No cascade, sweep, population, generator or compiler run was made. Exact rationals only.

## Artifacts

- `ClaudeRoot1Dec3HandoverV1.lean`: main draft. 46 theorems, each with `#print axioms`.
- `ClaudeRoot1Dec3ResidualStepV1.lean`: one rung into the residual. 4 theorems, each with `#print axioms`; it imports the main draft.
- `ClaudeRoot1Dec3BoxCheckV1.py`: exact Fraction check of the box inequalities and the domain-wide facts. **Owed: root run** (no shell was available here). An independent hand recomputation with exact fractions reports all 105 checks pass; that is not a script run.
- `ClaudeRoot1Dec3RecordV1.json`: status, gates and owed items.
- `ClaudeRoot1Dec3CheckpointV1.md` and `ClaudeRoot1Dec3ReportV1.md`: kept.

## Parent bounds and the existing transfer (read from source)

`Root1Domain g` (V4) is: `g0=1`, `g1,g2∈[2,3]`, `g3∈[4,5]`, `g4∈[5,6]`, `g5∈[7,8]`, `g6∈[25,26]`, `g1≤g2≤g3`. The paid `Parent g` is the same except that `g3∈[3,4]`.

V4 runs the paid tree on the reference vector `(1,2,2,3,g4,g5,g6)`. Its guards `9g3≤7g4` and `41g3≤7g6` are used only at the endpoints A `=9/g4` and G `=41/g6`. It reaches `CascadeFixes` through `exists_fixed_of_lonely` [PROVISIONAL: counting tool].

Scaled time is `R=8t`. Reader `xi` is in the way at `R` iff `|gi·R−8z|<1` for some integer `z`, and its next opening is then `(8z+1)/gi`.

## Main statement [DRAFT-L]

`ClaudeRoot1Dec3Handover.root1_cascade_fixes : Root1Domain g → (ReachesX g → XClear g) → CascadeFixes (readings g) (1/8)`

- `AReached g := 7g5<9g4 ∨ (31g5<9g6 ∧ 9g6<33g5 ∧ 7g6<33g4)`
- `ReachesX g := 7<g5 ∧ AReached g ∧ ((7g4<9g3 ∧ g3<g4) ∨ (39g4<9g6 ∧ 9g6<41g4 ∧ 7g6<41g3))`
- `XClear g := ¬(15g3<9g5<17g3) ∧ ¬(47g3<9g6<49g3) ∧ ¬(55g3<9g6<57g3)`

The proof script composes native `step` equalities through `IsMove`/`isMove_unique` and the paid `fixes_after_*` adapters, the same pattern as `Parent2529CascadeCompositionV1`. **It does not use `exists_fixed_of_lonely`.** Generic laws are reused, not reproved: `ratio_clear`, `ratio_phase`, `parent_move_of_latest_candidate`/`unique_blocker`, `parent_step_eq_of_move`/`of_clear`, `fixes_after_0..4`. The per-phase arithmetic is restated because the paid phase lemmas take `Parent g`, which requires `g3≤4`.

`guards_not_reachesX` [DRAFT-L]: the V4 guards exclude X. So the V4 guarded family is the `ReachesX`-false case, reached by the actual word with no counting bridge. Nothing is promoted until root accepts.

Coverage: all of `Root1Domain` except `ReachesX ∧ ¬XClear`, boundary faces included. On the tie face `g3=g4=5`, x3's reading at A is exactly 9, which is clear (`r1_A_x3_clear`).

## Mechanism (rule 22)

**(i) Feature.** Root1 differs from the paid parent only in `g3∈[4,5]`. On S (`R=1`), E (`R≤9/7`) and F (`R≤33/25`), x3's reading `g3·R` stays in `[1,7]` everywhere on Root1 (`5`, `45≤49`, `165≤175`), so those phases are unchanged [DERIVED; in the draft as the r1_S/E/F lemmas]. The paid parent's `h36 : 36≤7g4` equals `9·max(g3)≤7g4`, which is its own x3-clear-at-A guard. The V4 complement is exactly where x3's reading at A or G lies in `(7,9)`: x3 is within `1/8` of its first lap.

**(ii) Forcing.**
- x3 is in the way at lap `z=1`, so its next opening is `X=9/g3`.
- At A the other readers are clear on all of Root1. The only possible competing blocker is x6, with opening `41/g6`. Since `41g3≤205<225≤9g6`, x3 has the latest opening, so A→X is the actual step whether or not x6 is blocked (`r1_A_move_to_X` [DRAFT-L]).
- At G, which is reached only with x3 clear at A and `39g4<9g6<41g4`, x3 is the unique blocker (`r1_G_move_to_X` [DRAFT-L]).
- At X, x0 to x4 are clear on all of Root1. x5 and x6 are clear exactly under `XClear` (`r1_X_step_fixed` [DRAFT-L]).

**(iii) Same mechanism.** The setters are x5 at E (`9/g5`), x4 at A (`9/g4`) and x3 at X (`9/g3`). Each is the first-lap exit of the blocked reader with the latest opening, under the native max rule. X is the paid A-rung moved down one reader; no new law is introduced. G remains the paid terminal (x6 on lap 5).

## Nonempty open regions in the complement (box theorems [DRAFT-L]; arithmetic hand-rechecked)

| box | g3 | g4 | g5 | g6 | V4 guard failing | word |
|---|---|---|---|---|---|---|
| `BoxE` | (23/5,47/10) | (26/5,53/10) | (38/5,77/10) | (127/5,51/2) | both | S→E, fixed |
| `BoxAX` | (97/20,99/20) | (29/5,59/10) | (71/10,36/5) | (126/5,253/10) | A | S→E→A→X, fixed |
| `BoxAGX` | (443/100,9/2) | (29/5,59/10) | (71/10,36/5) | (129/5,259/10) | G only | S→E→A→G→X, fixed |

All three boxes have `g1∈(12/5,5/2)` and `g2∈(27/10,14/5)`.

## Residual, one further rung

- `r1_X_x5_phase` [DRAFT-L, all of Root1]: if `15g3<9g5<17g3`, then x5 is in the way at X on lap 2 and its next opening is `Y=17/g5`.
- `boxXY_facts` [DRAFT-L, open box `BoxXY` only]: the actual word is S→E→F→A→X→Y, fixed at Y. The box is `g3∈(439/100,441/100)`, `g4∈(137/25,138/25)`, `g5∈(369/50,371/50)`, `g6∈(1279/50,1281/50)`, with `g1,g2` as above. It lies in `ReachesX ∧ ¬XClear`. The setter is again a blocked reader's lap exit (x5, lap 2).

## Unproved remainder

- **`ReachesX ∧ ¬XClear` outside `BoxXY`** [DERIVED only]. The move from X goes to the latest opening present: `17/g5` (x5, lap 2), `49/g6` (x6, lap 6) or `57/g6` (x6, lap 7). `17/g5>49/g6` holds on all of Root1 (`17·25>49·8`). Whether `17/g5` or `57/g6` is later depends on the point. Landings after that move are **NOT UNDERSTOOD** outside `BoxXY`. At Y, x1 or x2 can be blocked elsewhere in Root1 (`17g2>7g5` is possible), so no extension of `BoxXY` is claimed.
- **Elsewhere**: other parent-1 residual cells and other roots are untouched and **NOT UNDERSTOOD**. No population, isolation-failure or proof-gap count is claimed.
- **Owed**: root compile and axiom prints for both drafts; root run of the box-check script.
