Rules: 1, 3, 7, 8, 9, 13, 15, 16, 18, 22.

# Root1 complement: x3 handover, report v1 (Claude, 2026-12-03)

Report-only. Status of every Lean item: **draft, uncompiled; root owns the compiler; no acceptance claimed.** No cascade, sweep, population, generator or compiler run. Exact rationals only.

## Artifacts

- `ClaudeRoot1Dec3HandoverV1.lean`: main draft (46 theorems, each with `#print axioms`).
- `ClaudeRoot1Dec3ResidualStepV1.lean`: one rung into the residual (4 theorems, each with `#print axioms`). It imports the main draft.
- `ClaudeRoot1Dec3BoxCheckV1.py`: exact Fraction check of every linear inequality the box theorems and the domain-wide lemmas use. **Owed: root to run** (`python3 -I`); no shell was available here. Every inequality was also checked by hand with exact rationals before writing it.
- `ClaudeRoot1Dec3CheckpointV1.md`: orientation checkpoint.

## Parent bounds and the existing transfer (read from source)

`Root1Domain g` (V4): `g0=1`, `g1,g2∈[2,3]`, `g3∈[4,5]`, `g4∈[5,6]`, `g5∈[7,8]`, `g6∈[25,26]`, `g1≤g2≤g3`. The paid `Parent g` (CascadeV3) is the same except `g3∈[3,4]`. V4 runs the paid tree on the reference vector `(1,2,2,3,g4,g5,g6)` and moves slow clearance to its endpoint; its guards `9g3≤7g4` and `41g3≤7g6` are used only at the endpoints A `=9/g4` and G `=41/g6`. V4 reaches `CascadeFixes` through `exists_fixed_of_lonely` [PROVISIONAL: counting tool].

Scaled time `R=8t` throughout. Reader `xi` is in the way at `R` iff `|gi·R − 8z| < 1` for some integer `z`. Its next opening is `R=(8z+1)/gi`.

## Theorem (draft)

`ClaudeRoot1Dec3Handover.root1_cascade_fixes`:
`Root1Domain g → (ReachesX g → XClear g) → CascadeFixes (readings g) (1/8)`.

- `AReached g := 7g5<9g4 ∨ (31g5<9g6 ∧ 9g6<33g5 ∧ 7g6<33g4)`.
- `ReachesX g := 7<g5 ∧ AReached g ∧ ((7g4<9g3 ∧ g3<g4) ∨ (39g4<9g6 ∧ 9g6<41g4 ∧ 7g6<41g3))`.
- `XClear g := ¬(15g3<9g5<17g3) ∧ ¬(47g3<9g6<49g3) ∧ ¬(55g3<9g6<57g3)`.

Every step is the native `step`, proved by `IsMove` and `isMove_unique` exactly as in `Parent2529CascadeCompositionV1`. **The proof does not use `exists_fixed_of_lonely`.** `guards_not_reachesX` shows the V4 guards exclude X, so on the V4 guarded family (including the residual slice) the draft gives the same conclusion by the actual word, without the counting bridge. Nothing is promoted until root accepts.

Coverage: all of `Root1Domain` except the exact residual `ReachesX ∧ ¬XClear`, including the boundary faces. The tie face `g3=g4=5` is handled: x3's reading at A is then exactly 9, which is clear (`r1_A_x3_clear`, second case).

## Mechanism (rule 22)

**(i) Distinguishing feature.** Root1 differs from the paid parent only in `g3∈[4,5]`. On S (`R=1`), E (`R=9/g5≤9/7`) and F (`R=33/g6≤33/25`), x3's reading `g3·R` stays in `[1,7]` for every Root1 point (`5`, `9·5≤7·7`, `33·5≤7·25`), so those phases are the paid ones. The paid parent's own `h36 : 36≤7g4` is `9·max(g3)≤7g4`, the x3-clear-at-A guard. The V4 complement is exactly where x3's reading at A or G lies in `(7,9)`: x3 is within `1/8` of its first lap.

**(ii) What forces the handover.** With lap index `z=1`, x3's next opening is `X = 9/g3`.
- At A, the other readers are clear on all of Root1 (`r1_A_clear_core`). The only other possible blocker is x6, whose opening is `41/g6`. Since `41g3≤205<225≤9g6`, x3's opening is the latest, so **A→X is the actual step whether or not x6 is blocked** (`r1_A_move_to_X`).
- At G, which the word reaches only with x3 clear at A and `39g4<9g6<41g4`, x3 is the unique blocker (`r1_G_move_to_X`).
- At X, x0 to x4 are clear on all of Root1 (`r1_X_clear_core`; e.g. `9g2≤27<28≤7g3`, and x4 sits in `[9,15]`). x5 and x6 are clear exactly under `XClear`: x5 in lap window `[9,15]` or `[17,23]`; x6 in `[41,47]`, `[49,55]` or `[57,63]`.

**(iii) Same mechanism.** The setter at E is x5 (`9/g5`), at A x4 (`9/g4`), and at X x3 (`9/g3`). Each is the first-lap exit of the blocked reader with the latest opening, under the native max rule. X is the paid A-rung moved down one reader. No new law is used. G is still the paid terminal: x6 on lap 5, laps `0,0,0,·,1,1,5`.

## Nonempty exact regions in the complement (draft box theorems)

All boxes are open products with rational endpoints, not sample vectors. Each box theorem proves `Root1Domain`, the stated guard failure, and the word.

| box | g3 | g4 | g5 | g6 | V4 guard failing | word |
|---|---|---|---|---|---|---|
| `BoxE` | (23/5,47/10) | (26/5,53/10) | (38/5,77/10) | (127/5,51/2) | both | S→E, fixed (no new handover; guards not needed off A/G) |
| `BoxAX` | (97/20,99/20) | (29/5,59/10) | (71/10,36/5) | (126/5,253/10) | A | S→E→A→X, fixed |
| `BoxAGX` | (443/100,9/2) | (29/5,59/10) | (71/10,36/5) | (129/5,259/10) | G only | S→E→A→G→X, fixed |

All boxes have `g1∈(12/5,5/2)` and `g2∈(27/10,14/5)`.

## Residual: one further rung (ResidualStep draft)

The residual is where X is reached and x5 or x6 is blocked there. x5 blocked at X means `15g3<9g5<17g3`: lap 2, next opening `Y=17/g5` (`r1_X_x5_phase`, proved on all of Root1). x6 blocked means lap 6 (`49/g6`) or lap 7 (`57/g6`). On the open box `BoxXY`, `boxXY_facts` proves the actual word S→E→F→A→X→Y, fixed at Y: `g3∈(439/100,441/100)`, `g4∈(137/25,138/25)`, `g5∈(369/50,371/50)`, `g6∈(1279/50,1281/50)`, with `g1,g2` as above. This box satisfies `ReachesX ∧ ¬XClear`, so it lies in the main theorem's residual. The setter is again a blocked reader's lap exit: x5, lap 2.

## Unproved remainder (scope stated exactly)

- `ReachesX ∧ ¬XClear` outside `BoxXY`: the first move from X is derived but not proved in general. It goes to the latest of the openings present: `17/g5` (x5, lap 2), `49/g6` (x6, lap 6), `57/g6` (x6, lap 7). `17/g5>49/g6` holds on all of Root1 (`17·25>49·8`). The comparison `17/g5` against `57/g6` depends on the point. Landings after that move are **NOT UNDERSTOOD** except on `BoxXY`. At Y, x1 or x2 can be blocked elsewhere in Root1 (`17g2>7g5` is possible), so no extension of `BoxXY` is claimed.
- Other parent-1 residual cells, other roots: not touched; NOT UNDERSTOOD.
- No population, isolation-failure or proof-gap count is claimed. The residual is not stated to be lonely-free.
- Owed: root compile of both drafts, the axiom prints, and the script run. The independent read-only review result goes in the JSON record. `rules-auditor`: see JSON.
