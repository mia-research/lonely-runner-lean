Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 U → V2 → fresh x1 → 9/g1 landing: report v1 (Claude, 2026-12-04)

Grade key:
- **[DRAFT]**: a complete Lean proof script, not compiled or accepted. Root is the sole compiler and reviewer.
- **[DERIVED]**: an exact hand derivation, not in Lean.
- **[L]**: root-accepted.

Exact rationals only. Scaled time R = 8t. No vectors, point trials, sweeps, populations, cascade/certifier/generator runs, compiler or LSP.

## Drift gate

1. **Item.** ACTUAL_REMAINING_WORK item 2. This report covers the landing at 9/g1 after the fresh x1 return on U → V2.
   - The band worker owns U → V2, the V2 fixed-or-x1 selector and the actual hE join. None of that is duplicated here.
2. **Actual context.** Root1Domain, ReachesX, YEntry, and:
   - U active: `63g5 < 17g6`;
   - x2 clear at Y: `17g2 ≤ 7g5`;
   - x2 active at U: `7g6 < 65g2`;
   - x1 clear at U: `65g1 ≤ 7g6`;
   - fresh x1 at V2, B1: `7g2 < 9g1 ∧ g1 < g2`.

   The W band, the A-direct route and the E guard come from [L] `ue_U_entry`. `uf_ctx` packages all of this as `UFCtx`, derived and not assumed.
   - Not used: the old Y-active-g2 history, X4-fresh phases, and the actual U x4 face.
3. **Derived.** `uf_fresh_landing_fixes : CascadeFixes (readings g) (9/g1/8)` on the whole actual context. This is an actual-branch CascadeFixes with no window premise.
4. **Reused.** [L]:
   - `ue_U_entry`;
   - `ratio_clear`, `ratio_phase`;
   - `parent_move_of_latest_candidate`, `parent_move_of_unique_blocker`, `parent_step_eq_of_clear`, `parent_step_eq_of_move`;
   - `reading_index_of_mem`, `fixes_after_zero_moves`, `fixes_after_one_move`, `rn_fixes_of_step`.
5. **Remainder.** See the last section.

Frame: the isolation is the instant where the actual word stops. Only active readers enter the latest-opening maximum, ties are non-strict, and closed window faces are clear. The chain below is a named sub-word of native openings. No clock, density, coverage, budget or cap is involved.

## Root guidance: verified

Every root claim checks, with the coefficients in the script (43 rows). There is one refinement, at 105/g6, where x4's upper face needs the A/W bound rather than the U face:

| claim | verification |
|---|---|
| actual E/A/W give 49g5 < 81g3 | 49g5 < 63g4 < 81g3 (`uf_derived`) |
| 105g3 > 17g6 | 81g3 > 49g5 > 343, so 105g3 > 36015/81 > 442 ≥ 17g6 |
| 103g3 < 17g6 | 55g3 < 9g6, and 103·9/55 < 17 |
| at 25/g5: x3 in (15,17), x6 in (89,95) | 25·49/81 > 15 and 25g3 < 17g5; 25·63/17 > 89 and 650 ≤ 665 |
| at 105/g6: x4 in [17,23] | lower `g3 < g4`; upper: `65g4 ≤ 15g6` gives only 24.2 > 23, so the A/W bound `g4 < 81g6/385` is used instead (105·81/385 < 23) |
| x6 lap 11 forces x5; x6 lap 12 forces x3 | 23·9·26/87 < 63 and 17·89/63 < 25; 855 = 9·95 = 15·57 and 81·97/495 < 17 |
| when 9/g1 > 105/g6, the landing is clear | covered by the fixed case: x6 in [105, 5265/49) ⊂ [105,111]; x3 > 17 and < 23; x5 > 28 |

## Readers at 9/g1 [DRAFT `ClaudeRoot1UFreshDec4PhaseV1.lean`]

The reading is 9gi/g1. The bounds used are `65g1 ≤ 7g6` and `49g6 < 585g1`.

| reader | range | in way | opening | lemma |
|---|---|---|---|---|
| x0 | [1,7] | never | — | `uf_V1_core` |
| x1 | 9 | never | — | `uf_V1_core` |
| x2 | [9, 81/7) | never | — | `uf_V1_core` |
| x4 | (17, 23) | never | — | `uf_V1_core` |
| x3 | [9, 23] | (15,17) only | 17/g3 | `uf_V1_x3_inway` |
| x5 | [17, 31] | (23,25) only | 25/g5 | `uf_V1_x5_inway` |
| x6 | [81, 111] | (87,89), (95,97), (103,105) | 89/g6, 97/g6, 105/g6 | `uf_V1_x6_inway` |

## The actual opening chain [DRAFT `ClaudeRoot1UFreshDec4LandingV1.lean`]

**At 9/g1.** The cases are taken in this order:
1. **x6 is in lap 13.** The cascade moves to 105/g6 (`uf_V1_move_105`). 105/g6 is later than 17/g3, 25/g5, 89/g6 and 97/g6.
2. **Otherwise, x3 is in way.** It moves to 17/g3 (`uf_V1_move_17`). Here 25g3 < 17g5, and 89g3 and 97g3 are both < 17g6.
3. **Otherwise, x5 is in way.** It moves to 25/g5 (`uf_V1_move_25`). Here 89g5 < 25g6. x6 in lap 12 would force x3 in way, so it is excluded.
4. **Otherwise.** The landing is fixed (`uf_V1_fixed`). x6 in lap 11 would force x5 in way, and x6 in lap 12 would force x3.

**Later moves:**
- **25/g5 → 17/g3** (`uf_25_move`). x3 is the sole blocker.
- **17/g3 → 105/g6** (`uf_17_move`). x6 is the sole blocker; its reading is in (103,105).
- **105/g6 is fixed** (`uf_105_fixed`) whenever `9g6 ≤ 105g1`. Each route supplies this from the forward order of its own openings:
  - case 1: from the x6 lap-13 window itself;
  - via 17/g3: `9g3 ≤ 17g1` with `17g6 < 105g3`;
  - via 25/g5: `9g5 ≤ 25g1` with `25g3 < 17g5`, which gives `9g3 ≤ 17g1`.

**Result** [DRAFT]:
- `uf_fixes_V1` and `uf_fresh_landing_fixes` give CascadeFixes at 9/g1/8. The longest actual word is 9/g1 → 25/g5 → 17/g3 → 105/g6.
- `uf_V2_fixes_of_move` is an adapter. If the band's V2 selector gives `IsMove (9/g2/8) (9/g1/8)`, the cascade from V2 fixes. That move is not proved here.

## Rule 22: exceptions and complement

- **Exceptions inside this branch:** none. Every reader at every instant on the chain is either clear on a closed face or the named sole or latest blocker. No window is left as a premise.
- **Different mechanism, owned elsewhere.** The V2 selector itself, meaning whether V2 is fixed or moves to 9/g1, and the hE join belong to the band worker.
- **Remaining complement of the U clause after both pieces:** none on the actual U branch, if the band's V2 selector delivers "fixed or → 9/g1" under the same `UFCtx` hypotheses.
  - Not claimed until root composes the band file with `uf_V2_fixes_of_move`.
  - Any V2 outcome other than fixed or 9/g1 remains NOT UNDERSTOOD.

This is conditional on the composition. It is not Root1 closure. No covering or counting claim is made.

## Owed

- Root serial compile, in order:
  1. `ClaudeRoot1UFreshDec4PhaseV1.lean` (9 theorems; imports [L] `ClaudeRoot1UEntryDec4V1`);
  2. `ClaudeRoot1UFreshDec4LandingV1.lean` (14 theorems).

  Every theorem has `#print axioms`.
- Root run of `ClaudeRoot1UFreshDec4CheckV1.py` (43 rows).
- Root math and frame review.
