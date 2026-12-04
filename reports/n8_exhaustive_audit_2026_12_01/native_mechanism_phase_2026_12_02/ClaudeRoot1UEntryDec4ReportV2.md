Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 actual U entry and the Y → U → V1 terminal: report v1 (Claude, 2026-12-04)

Grade key:
- **[DRAFT]**: a complete Lean proof script, not compiled or accepted. Root compiles serially; the root reviewer reviews.
- **[DERIVED]**: an exact hand derivation, not in Lean.
- **[L]**: root-accepted.

Exact rationals only. Scaled time R = 8t. No vectors, point trials, sweeps, populations, cascade/certifier/generator runs, compiler or LSP. No internal reviewer.

## Drift gate

1. **Item.** ACTUAL_REMAINING_WORK item 2, the chain ReachesX → ¬XClear → YEntry → tail, restricted to the U clause of the tail. U is the move Y → 65/g6 with `63g5 < 17g6`.
2. **Actual state.**
   - `ReachesX`, `AReached` (E: `7g5 < 9g4`; F: `31g5 < 9g6 < 33g5 ∧ 7g6 < 33g4`) [L].
   - Route: A-direct (`7g4 < 9g3 ∧ g3 < g4`) or G (`39g4 < 9g6 < 41g4 ∧ 7g6 < 41g3`) [L].
   - `YEntry`: X5 / Z / W [L].
   - The slow handover at U [L `Root1USlowReturnRollingDec3V2`]: `actual_Y_entry_U_x4_clear`, `U_move_to_V1`, `y_core_clear_from_actual_entry`.
3. **Derived.**
   - The actual entry eligibility for U, proved from the history and not assumed.
   - x4 is clear at every slow landing.
   - The terminal Y → U → V1 when x1 is active at U.
   - A family theorem whose U clause no longer asks for anything on that branch.
4. **Reused.**
   - [L]: everything in item 2 above, plus FreshComposeV2 (`YTailOKF`, `V2TailOKF`, `rf_tailN_of_F`), ComposeV3 (`rv_fixes_from_Y`), AssemblyV3 / TailV3 (`rn_X_selector`, `rn_Y_move_to_U`, `rn_Z_*`, `rn_W_*`, `rn_prefix_to_X`, `root1_cascade_fixes`, `UClear`).
   - **Not yet checked by root:** band `Root1USlowLandingRollingDec3V5.V1_clear_except_x4`. It is imported and not duplicated.
5. **Remainder.** Listed under the complement section below.

Frame: the isolation is the instant where the actual word stops. Only active readers enter the latest-opening maximum, ties are non-strict, and closed faces are clear. No clock, density, coverage, budget, cap or floor.

## 1. Actual U entry [DRAFT `ClaudeRoot1UEntryDec4V1.lean`]

Every root coefficient was re-verified (script rows 1–9).

| entry + U | route / A | contradiction | lemma |
|---|---|---|---|
| Z (`15g6 < 49g5`) | any | 945g6 < 3087g5 < 833g6 | `ue_U_not_Z` |
| X5 (`15g3 < 9g5`) | A-direct, E | 735g5 < 1215g3 < 729g5 (U not needed) | `ue_U_not_X5` |
| X5 | A-direct, F | 49g6 < 231g4 < 297g3, and 105g3 < 63g5 < 17g6, so 5145g6 < 5049g6 | `ue_U_not_X5` |
| X5 | G | 7g6 < 41g3, with 105g3 < 17g6: 735 > 697 | `ue_U_not_X5` |
| W (`55g3 < 9g6`) | G | 385g3 < 63g6 < 369g3 | `ue_U_entry` |
| W | A-direct, F | 2695g3 < 441g6 < 2673g3 | `ue_U_entry` |

`ue_U_entry : Root1Domain → ReachesX → YEntry → 63g5 < 17g6 → WBand ∧ ¬X5Band ∧ A-direct ∧ 7g5 < 9g4`.

The actual U entry is therefore W, then A-direct, with the E guard holding.

## 2. x4 at slow landings [DRAFT]

`ue_slow_x4_clear` covers any slow landing 9/s with `17s ≤ 7g5` (s clear at Y) and `7g6 < 65s` (s active at U). The reading 9g4/s is pinned between two faces:
- **Lower face:** `17s ≤ 7g5 < 9g4`, from the E guard.
- **Upper face:** `9g4 < (135/7)s ≤ 23s`, from the actual U face `65g4 ≤ 15g6` [L].

So x4 is clear on lap 2.

Instances:
- **`ue_V1_x4_clear` (s = g1).** `17g1 ≤ 7g5` comes from `17g2 ≤ 7g5` together with `g1 ≤ g2`.
- **`ue_V2_x4_clear` (s = g2).** This uses x2 activity at U only. The x1 hypothesis is **not** applied to V2.

## 3. Terminal Y → U → V1 [DRAFT `ClaudeRoot1UEntryDec4TerminalV2.lean`; depends on band V5]

- `ue_V1_step_fixed`: at V1, all readers except x4 are clear [band V5 `V1_clear_except_x4`], and x4 is clear by `ue_V1_x4_clear`. Hence `step (readings g) (9/g1/8) = 9/g1/8`.
- `ue_U_fixes_V1`: the move U → V1 [L `U_move_to_V1`], then the fixed point, gives CascadeFixes at 65/g6.
- `ue_Y_fixes_U_V1`: the move Y → U [L `rn_Y_move_to_U`], then the above, gives CascadeFixes at 17/g5.

Every hypothesis comes from the actual history: Root1Domain, ReachesX, YEntry, x2 clear at Y, U active, and x1 active at U. No fixed-point endpoint is assumed and no universal premise is opaque.

Family theorem:
- `YTailOKFU` is `YTailOKF` with its U clause restricted to x1 clear at U (`65g1 ≤ 7g6 → UClear`).
- `ue_tailFU_of_F : YTailOKF → YTailOKFU` holds; it is a weakening only.
- `ue_fixes_from_Y`, `ue_fixes_from_X` and `ue_residual_cascade_fixes` lead to `ue_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKFU g) → CascadeFixes (readings g) (1/8)`.

This is conditional and is not Root1 closure. No strictness or nonemptiness of the discharged case is claimed.

I based this on the accepted `YTailOKF` rather than on `YTailOKP`, because HistoryPruneComposeV2 is still being checked. Lifting to P is one more case split by the P → F lemma.

## 4. Remaining complement of the U clause (rule 22)

On the actual U branch (W entry, A-direct, E), the x4 face at U is already clear [L]. So `¬UClear` means x2 is active at U.

- **x1 active at U.** Terminal, as in section 3, once band V5 is accepted.
- **x1 clear at U, x2 active at U** (`65g1 ≤ 7g6 < 65g2`). This is U → V2 = 9/g2 [L `U_move_to_V2`]. At V2:
  - x4 is clear [DRAFT `ue_V2_x4_clear`].
  - x3, x5 and x6 are clear by band V5's generic-s lemmas, when those are accepted.
  - **The fresh x1 at V2 is NOT paid:**
    - (i) Feature: the reading 9g1/g2 with `g1 ≤ g2` and `65g1 ≤ 7g6`.
    - (ii) Forcing: x1 was clear at U, and the later instant 9/g2 moves its reading.
    - (iii) Mechanism: the same lap-exit law as before, at x1's lap-1 or lap-0 face. Not derived here.

  This is the only open piece of the U clause. NOT UNDERSTOOD.

The other tail clauses are unchanged; see the HistoryPrune and X4Fresh reports.

No isolation failure is asserted.

## Owed

- Root serial compile:
  1. `ClaudeRoot1UEntryDec4V1.lean` (6 theorems; imports only the [L] `Root1USlowReturnRollingDec3V2`);
  2. after band V5 is checked, `ClaudeRoot1UEntryDec4TerminalV2.lean` (8 theorems).

  Every theorem has `#print axioms`.
- Root run of `ClaudeRoot1UEntryDec4CheckV1.py` (13 rows).
- Root mathematical frame review, including the step from "x4 face clear at U" to "¬UClear means x2 active".

No saved-cell, coverage or count claim is made.

Root checked overlay (Dec4): EntryV1 and dependency-only TerminalV2 are accepted exit0, 6+8=14 standard-three axiom declarations. BandV5 supplies the actual all-other-reader lemma; BandV4 failed generic-s restrictions and is not credited. CommonV19 accepted; root arithmetic checker passed 13 exact coefficient rows. Actual U→V1 fixes when x1 active at U; U→V2/fresh-x1 still remains. Universal Root1 theorem is conditional, not a global proof. Prior ReportV1 and TerminalV1 remain unchanged.
