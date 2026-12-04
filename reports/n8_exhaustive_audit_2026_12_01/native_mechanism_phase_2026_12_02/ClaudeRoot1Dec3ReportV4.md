Rules: 1, 13, 15, 16, 18, 22.

# Root1 complement: x3 handover, report v4 (Claude work, root scope clarification, 2026-12-03)

This version retains Claude's corrected v3 and clarifies two scope phrases after root review. Earlier reports are preserved unchanged. No proof edits were made. Scaled time is R = 8t.

## Status

Root compiled each source in isolation:

- `ClaudeRoot1Dec3HandoverV1`: exit 0. All 46 declarations print `propext, Classical.choice, Quot.sound`. Record: `ClaudeRoot1Dec3HandoverV1.check_v1.json`, source sha256 `d0471239…effaad`.
- `ClaudeRoot1Dec3ResidualStepV1`: exit 0. All 4 declarations print the standard three axioms. Record: `ClaudeRoot1Dec3ResidualStepV1.check_v1.json`, source sha256 `ce1e2ec5…5c6626`.
- `ClaudeRoot1Dec3BoxCheckV1.py`: root executed it, exit 0, ALL PASS, **116 checks**. The split is BoxE 19, BoxAX 21, BoxAGX 23, BoxXY 37, Root1Domain facts 16. Record: `ClaudeRoot1Dec3BoxCheckRootRecordV1.json`.
  - This replaces the earlier figure of 105 in ReportV2 and RecordV1. That figure omitted the 11 extra 7<g5 / ordering rows. It was a miscount in the hand recomputation, not a script result.

The common import, hash verification and CURRENT_STATE belong to root.

## Results [L]

**`root1_cascade_fixes`** [L]: `Root1Domain g → (ReachesX g → XClear g) → CascadeFixes (readings g) (1/8)`.

- **What the proof uses.** Every step is the actual native `step`. The proof reuses generic paid tools only: `ratio_clear`, `ratio_phase`, `parent_move_of_*`, `parent_step_eq_of_*` and `fixes_after_*`. It does not use `exists_fixed_of_lonely`.
- **Scope.** It is a conditional family result on the whole continuous parent-1 domain `Root1Domain`, not only on the illustrative boxes. It is not a closure of all of Root1: the residual `ReachesX ∧ ¬XClear` is excluded.
- **The tie face** `g3 = g4 = 5` is handled.

**`guards_not_reachesX`** [L]: the V4 guards exclude X. The V4 guarded family stays paid as before. The new theorem gives the same conclusion there by the actual word, without the counting bridge.

**Box theorems** [L] give the actual words on the following open subdomains. Their interval bounds are nonempty by exact arithmetic [DERIVED]; no separate Lean existential witness theorem is claimed:

| box | word |
|---|---|
| `BoxE` | S→E |
| `BoxAX` | S→E→A→X |
| `BoxAGX` | S→E→A→G→X |
| `BoxXY` (in the residual) | S→E→F→A→X→Y, with Y = 17/g5 |

`r1_X_x5_phase` [L]: on all of Root1Domain, if x5 is blocked at X, its next opening is Y = 17/g5.

## Mechanism (rule 22), with the guard-failure wording corrected

**(i) Distinguishing feature.**

- **At A** (R = 9/g4), failure of the guard 9g3 ≤ 7g4 gives 7 < 9g3/g4 ≤ 9. The upper value 9 occurs only at g3 = g4 = 5, and that reading is clear. So x3 is blocked at A exactly when 7g4 < 9g3 and g3 < g4. Only the strict case is active.
- **At G** (R = 41/g6), failure of the guard 41g3 ≤ 7g6 gives 7 < 41g3/g6 < 9. The upper bound is strict on all of Root1 because 41g3 ≤ 205 < 225 ≤ 9g6. Here x3 is blocked whenever the guard fails.
- **At S, E and F**, x3's reading stays in [1,7] on all of Root1, so those phases are the paid ones.

**(ii) What forces the handover.**

- A blocked x3 is on lap 1, and its next opening is X = 9/g3.
- At A this opening is later than x6's 41/g6, so A→X is the actual step even when x6 is also blocked.
- At G, x3 is the only blocked reader.
- At X, x0 to x4 are clear on all of Root1, and x5 and x6 are clear exactly under `XClear`.

**(iii) Same mechanism.** The step at X uses the same rule as the paid E and A steps: the blocked reader with the latest opening sets the next time at its first-lap exit. The setter moves down one reader each time: x5 at E, x4 at A, x3 at X.

## Not understood / not claimed

- **`ReachesX ∧ ¬XClear` outside `BoxXY`: NOT UNDERSTOOD.** When X is blocked, the next move uses the latest candidate among 17/g5, 49/g6 and 57/g6 whose reader is active in the corresponding band; absent candidates do not enter the maximum. This general residual classification is derived by hand, not in Lean. Later landings, including interactions with g1 and g2 at Y (17g2 > 7g5 is possible), are not derived.
- **Saved residual cells.** The family theorem applies to every point of Root1Domain that meets its hypothesis. No membership, coverage or count against the saved residual cells is claimed without an exact join. Other roots are not addressed.
- **No counts claimed.** No population, isolation-failure or proof-gap count is claimed.
