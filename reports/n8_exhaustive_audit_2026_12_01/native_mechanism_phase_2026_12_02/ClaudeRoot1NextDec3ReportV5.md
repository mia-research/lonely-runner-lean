Rules: 1, 13, 15, 16, 18, 22.

# Root1 residual after X: report v5 (Claude work, root verification update, 2026-12-03)

Successor to ReportV4, with all earlier versions preserved. Root has now accepted all five modules, including import/documentation successors TailV3, AssemblyV3 and ReachabilityV2; their mathematical statements and namespaces are unchanged. The unsupported U-entry restriction remains withdrawn; no point examples are needed for this scope correction.

Grade key: **[L]** = root-accepted (exit 0, standard three axioms). **[L]** = complete Lean proof script, not compiled; root owns the compiler. **[DERIVED]** = exact hand derivation, not in Lean. No cascade, sweep, population or generator run. Root performed the isolated compiler checks. Exact rationals only. R = 8t.

## Corrections to ReportV3

1. **Shadow gap (x3 at V1/V2)** (root/reviewer). V3 listed x3 on lap 2 as a possible blocker at V1, "possible only on the Z entry". The Z entry has no slow return, and on the other two entries x3 is clear at the actual V. So x3 is **automatically clear** at the actual slow return under `YEntry`; it is not an unexplained branch. Derivation below; Lean in ReachabilityV1.
2. **Overstated unconditional branches** (root/reviewer). V3 said X→Z→Y and X→W→Y were fixed "with no extra hypothesis". In AssemblyV2, `rn_fixes_from_X` and every theorem above it take `hY : YEntry g → YTailOK g`, and they use it on all three Y entries. What AssemblyV2 checks is the conditional claim stated under "Exact claims". W→Y can have slow returns, so not every W→Y path is fixed at Y. X→Z→Y is unconditional only through ReachabilityV1's `rn_residual_Z_branch_fixes` [L].
3. **Withdrawn: "the U branch is reachable only through W→Y"**. The Z entry is excluded by accepted `rn_Z_entry_no_lap8`. No accepted theorem excludes U on every direct-X5 entry under the full prefix; that restriction is not claimed.

## Frame (rule 1, rules 2/3)

The object is the actual cascade on one Root1 arrangement's readings, each a positive speed difference from the subject. The isolation is located at the instant where the actual word stops (`CascadeFixes`), reached by `IsMove` steps from the paid prefix S→E(→F)→A(→G)→X. Clearance is checked per runner at that instant: each frozen reading keeps its own window (`ratio_clear` at an explicit lap). There is no time budget, move cap or rate.

## Files and status

| file | decls | status |
|---|---|---|
| `ClaudeRoot1NextDec3SelectorV1.lean` | 10 | **[L]** root: exit 0, standard three axioms |
| `ClaudeRoot1NextDec3LandingV2.lean` | 20 | **[L]** root: exit 0, standard three axioms |
| `ClaudeRoot1NextDec3TailV3.lean` | 5 | **[L]** root: exit 0, standard three axioms |
| `ClaudeRoot1NextDec3AssemblyV3.lean` | 7 | **[L]** root: exit 0, standard three axioms |
| `ClaudeRoot1NextDec3ReachabilityV2.lean` | 8 | **[L]** root: exit 0, standard three axioms |
| `ClaudeRoot1NextDec3CheckV1.py` | — | root run: exit 0, ALL PASS |

Retained, uncredited: LandingV1, TailV1, AssemblyV1 (`le_of_not_lt`; Mathlib grep in ReportV3).

## Exact claims

**AssemblyV2 [L], as stated.**
- `rn_residual_cascade_fixes : Root1Domain g → ReachesX g → ¬XClear g → (YEntry g → YTailOK g) → CascadeFixes (readings g) (1/8)`.
- `rn_root1_cascade_fixes_ext : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOK g) → CascadeFixes (readings g) (1/8)`.
- Inside the proof, `hY` is used only when the actual word reaches Y. The two endings at X that are fixed without reaching Y (X→Z with `49g5 ≤ 15g6`; X→W with `17g6 ≤ 57g5`) never use it. No standalone theorem drops `hY` for the W ending.
- Both statements are conditional. Neither closes Root1 unconditionally. The accepted ReachesX→XClear theorem is not credited as closure either.

**ReachabilityV1 [L], new.**
- `rn_slow_x3_face : Root1Domain g → YEntry g → d ≤ 3 → 7g5 < 17d → 9g3 ≤ 15d` (arbitrary real d).
- `rn_Z_entry_no_slow : Root1Domain g → 15g6 < 49g5 → d ≤ 3 → 17d ≤ 7g5`.
- `rn_Z_entry_no_lap8 : Root1Domain g → 15g6 < 49g5 → 17g6 ≤ 63g5`.
- `rn_Z_entry_tailOK : Root1Domain g → 15g6 < 49g5 → YTailOK g`.
- `rn_tail_of_reduced : Root1Domain g → YEntry g → YTailOKR g → YTailOK g`. `YTailOKR` is `YTailOK` with the x3 faces removed (`VClear1R`, `VClear2R`); the branch premises are unchanged.
- `rn_residual_cascade_fixes_R : Root1Domain g → ReachesX g → ¬XClear g → (YEntry g → YTailOKR g) → CascadeFixes (readings g) (1/8)`.
- `rn_root1_cascade_fixes_ext_R : Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOKR g) → CascadeFixes (readings g) (1/8)`.
- `rn_residual_Z_branch_fixes : Root1Domain g → ReachesX g → ¬XClear g → ¬X5Band g → ZBand g → CascadeFixes (readings g) (1/8)`, with no tail hypothesis. A W entry is excluded here because ZBand and WBand together give `55g3 < 49g3`.

## Derivations (rule 22: feature, forcing, same/different)

**Z entry has no slow return [DERIVED; L `rn_Z_entry_no_slow`].** A slow return `7g5 < 17d` with `d ≤ 3` gives `g5 < 51/7 = 357/49`. Z→Y needs `15g6 < 49g5` with `g6 ≥ 25`, so `g5 > 375/49`. Feature: x5 must be fast to block at Z, and slow to let a slow reader block at Y. Forcing: these two bounds on g5 are disjoint.

**Z entry has no lap 8 [DERIVED; L `rn_Z_entry_no_lap8`].** `63g5 > (945/49)g6 > 17g6`. So the step out of Y from a Z entry is either W (lap 7, then fixed, as in the accepted `rn_W_step_fixed`) or Y fixed. `YTailOK` is vacuous there: all three of its branch premises are false.

**x3 face at the actual slow return [DERIVED; L `rn_slow_x3_face`].** At V = 9/d, x3 is clear at lap 1 iff `9d ≤ 9g3 ≤ 15d`. The lower face holds because `d ≤ 3 < 4 ≤ g3`. The upper face, by entry:
- direct X5→Y: from `15g3 < 9g5` and `7g5 < 17d`, `105g3 < 63g5 < 153d`, so `9g3 < (459/35)d ≤ 15d` (d > 0);
- W→Y: from `55g3 < 9g6 ≤ 234` and `17d > 7g5 ≥ 49`, `9g3 < 2106/55 < 735/17 < 15d`;
- Z→Y: no slow return (above).

Same mechanism: x3 set X at its lap-1 exit and stays inside lap 1 at the later instant V.

## NOT UNDERSTOOD (exact)

The remaining set is `ReachesX ∧ ¬XClear ∧ YEntry ∧ ¬YTailOKR`. The Z entry is excluded (`rn_Z_entry_tailOK`, L), so the entry is direct X5→Y or W→Y. Branches, with the next actual blocker candidates [DERIVED]; what happens after them is NOT UNDERSTOOD:

- **x1 returns (`7g5 < 17g1`), `¬VClear1R`:** x4 on lap 2 (opening 17/g4), or x6 on lap 10 (opening 81/g6). Which opens later depends on the point.
- **x2 returns (`17g1 ≤ 7g5 < 17g2`), `¬VClear2R`:** x1 on lap 1 (opening 9/g1, when `7g2 < 9g1` and `g1 ≠ g2`), x4 on lap 2 (17/g4), or x6 on lap 10 (81/g6).
- **x6 on lap 8 at Y (`63g5 < 17g6`, both slow readers clear), `¬UClear`:** x1/x2 on lap 1 (9/gi), or x4 on lap 2 (17/g4). The Z entry is excluded; through which of the direct and W entries it is reachable is NOT UNDERSTOOD (correction 3).

No isolation failure is asserted for any of these.

## Gates

- Isolated reviewer on ReachabilityV1 (read-only, no compiler): no defect found; every linarith goal given an explicit linear combination; unfold shapes, rcases patterns and argument orders matched. Possible unused-variable linter warnings only.
- Rules-auditor on this report: one rule-18 finding (an ungraded verdict word in correction 3); fixed in this text.
- Root subsequently compiled all five exact source versions listed above: 50 printed declarations, all using only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope

- No saved-cell membership, coverage or count is claimed (band worker). Item 1 belongs to the h1 worker.
- No counting bridge is used. No population or gap count is claimed.
- Common import: `IntegratedNativeResultsV8`; final source/output/dependency verification: `THREE_ASSIGNMENTS_VERIFICATION_v1.json`.
