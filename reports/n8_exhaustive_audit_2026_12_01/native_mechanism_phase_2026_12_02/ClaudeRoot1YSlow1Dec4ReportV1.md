# ClaudeRoot1YSlow1Dec4 — first Y slow return, whole branch (ReportV1)

Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22. Claude, 2026-12-04, Actual Remaining Work item 2.
Grade: **DRAFT**. Nothing here is compiled. Root owes the compile in this order: PhaseV1, WGV1, XFAV1, ComposeV1.

## 0. Drift gate

- Accepted imports used: `Root1USlowReturnRollingDec3V2` (`y_core_clear_from_actual_entry`, `YEntry`) and the chain it opens. This includes `rn_Y_move_to_V1`, `rn_V1_step_fixed`, `rn_slow_x3_face`, `rn_Z_entry_no_slow` and `rn_fixes_of_step`.
- Root1Domain is re-read from `Root1EndpointSlowTransferV*.lean`: g0 = 1, g1, g2 ∈ [2,3], g3 ∈ [4,5], g4 ∈ [5,6], g5 ∈ [7,8], g6 ∈ [25,26], g1 ≤ g2 ≤ g3.
- Not used: the VClear1R premise, any x3-window premise, UFCtx, the U closure, and the YTailNoU assembly. The band worker owns the last two.

## 1. Statement

`ys_Y_fixes (hp : Root1Domain g) (hR : ReachesX g) (hE : YEntry g) (h1 : 7g5 < 17g1) : CascadeFixes (readings g) (17/g5/8)`.

The proof dispatches on the actual entry (`ys_fixes_V1`) and then applies the accepted move Y = 17/g5 → 9/g1.

## 2. Entry pruning (`ys_entry`), from the full actual prefix

| entry | outcome | exact reason |
|---|---|---|
| Z | excluded | [L] `rn_Z_entry_no_slow` (15g6 < 49g5 ⇒ 17g1 ≤ 7g5) contradicts h1 |
| W, G route | excluded | 385g3 < 63g6 < 369g3 |
| W, F with A-direct | excluded | 2695g3 < 441g6 < 2673g3 |
| W | ⇒ A-direct ∧ E | this does not depend on U |
| X5, E with A-direct | excluded | 735g5 < 1215g3 < 729g5 |
| X5 | ⇒ G route (E or F), or A-direct with F | |

## 3. Chains (every instant is an actual selected opening; closed faces are clear; ties are non-strict)

At 9/g1, x0, x1, x2, x3 and x5 are clear on every entry. x3 is clear by [L] `rn_slow_x3_face`. Only two readers can block: x4 in (15,17), opening 17/g4, and x6 in (79,81), opening 81/g6.

**W (A-direct, E), `ysw_fixes_V1`.** The cascade takes at most two moves and ends at max(17/g4, 81/g6). At 17/g4, x6 is the only possible blocker (z = 10). At 81/g6 every reader is clear. The x5 bound 81g5 < 23g6 comes from E, A and W.

**X5, G route, `ysxg_fixes_V1`.** On G, 17/g4 < 81/g6 always holds. Both landings have every reader clear: x6 sits at z = 9 at 17/g4, and x5 is bounded by 553g5 < 1343g1 < 153g6 at 81/g6.

**X5, A-direct, F, `ysxfa_fixes_V1`.** The steps are:

| instant | possible blocker | opening | otherwise |
|---|---|---|---|
| 9/g1 | x6 in (79,81) | 81/g6 (the latest, since 17g6 < 81g4) | x4 in (15,17) → 17/g4, else fixed |
| 17/g4 | x5 in (23,25) | 25/g5 | x6 in (79,81) → 81/g6, else fixed |
| 81/g6 | x5 in (23,25) | 25/g5 | fixed |
| 25/g5 | x6 in (87,89), lap 11 | 89/g6 | fixed (x3 clear: 25g3 < 15g5) |
| 89/g6 | x3 in (15,17) | 17/g3 | fixed |
| 17/g3 | none (x6 ∈ [97,103]) | | fixed |

Candidate order at 17/g4: 81/g6 < 25/g5, because 81g5 < 25g6. The longest word is 9/g1 → (17/g4 or 81/g6) → 25/g5 → 89/g6 → 17/g3, which is at most five moves.

Facts derived inside XFA:
- 17g6 < 81g4
- 81g5 < 25g6
- 1225 < 297g3
- 105g3 < 459
- 735g4 < 4131
- 175 < 33g4

The 17/g4 → 81/g6 forward condition 9g6 ≤ 81g1 is derived: 153g6 < 729g4 ≤ 1377g1.

## 4. Corrections to root guidance (exact)

- **W.** The predicted 25/g5 → 17/g3 → 105/g6 chain does not occur on the first Y slow return from W. x5 is clear at both 17/g4 and 81/g6 (rows "W: 81*729/2695 < 23" and the 81g5 < 23g6 bound), so the cascade stops at max(17/g4, 81/g6). The 25/g5 chain belongs to the U context. It does not belong here.
- **X5.** This is confirmed and sharpened. At 25/g5, x3 is clear, and fast x6 on lap 11 gives 89/g6. That step is followed by a further x3 opening, 17/g3, when 15g6 < 89g3. After that every reader is clear.
- **UFCtx.** It is not forced and not used. Here g1 > 49/17, and on XFA g1 > 1575/561.

## 5. Rule-22 complement

There is none inside the branch, provided the four modules compile. Every case split is a two-way split on a strict window with a closed complement. If root's compile fails at any step, that step is NOT UNDERSTOOD until it is repaired. It must not be wrapped as a premise.

## 6. Artefacts and what is owed

- `ClaudeRoot1YSlow1Dec4PhaseV1.lean`: 8 theorems.
- `ClaudeRoot1YSlow1Dec4WGV1.lean`: 11 theorems.
- `ClaudeRoot1YSlow1Dec4XFAV1.lean`: 29 theorems.
- `ClaudeRoot1YSlow1Dec4ComposeV1.lean`: 2 theorems.
- Each theorem has a `#print axioms` line. The expected axioms are ⊆ {propext, Classical.choice, Quot.sound}. This is unverified.
- `ClaudeRoot1YSlow1Dec4CheckV1.py`: 55 exact Fraction rows, with no placeholder rows. Root owes the run; I checked the rows by hand only.
- The XFA bounds were checked by hand against Root1Domain and the PhaseV1 signatures. A hand check is not a compile.

## 7. Scope

This is the first Y slow return branch only. It makes no Root1 closure claim and no covering or counting claim. Composition with the U closure and the YTailNoU consumer belongs to the band worker.
