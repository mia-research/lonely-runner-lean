# Fix Note: ZCodeTailKOneActiveDec4 CoreV2 / CasesV2 / JoinV2

Rules: 13, 16, 18.

## Exact Diagnostic Addressed

- Root serial check of `ZCodeTailKOneActiveDec4CoreV1.lean` (`ZCodeTailKOneActiveDec4CoreV1.check_v1.log`) reported:
  1. Errors at lines 171 and 176 inside `actual_history_c_active_K_separates_x`: calling `scaled_gap_mul` with `(by linarith [hcb])` left the slower speed `a` as an unconstrained metavariable `?m` during `linarith` elaboration (`1 * b ≤ 3 * ?m`).
  2. Minor unreachable-tactic warning at line 91 in `speed_ratio_from_interval`: `field_simp [hp.ne'] <;> ring` (`field_simp [hp.ne']` already closed the goal).
- All 12 other declarations in `CoreV1` had standard `[propext, Classical.choice, Quot.sound]` footprints. No mathematical counterexample occurred.

## Preservation and Successor Changes

- **All V1 artifacts are preserved completely unchanged** (`CoreV1.lean`, `CasesV1.lean`, `JoinV1.lean`, `ReportV1.md`, `CheckpointV1.txt`, plus root's `CoreV1.check_v1.*`).
- **`ZCodeTailKOneActiveDec4CoreV2.lean`** (14 theorems, all `#print axioms`):
  - Pre-types `have hcb1 : 3 * c < 1 * b := by linarith only [hcb]` and passes explicit `(a := ...) (b := ...) (p := ...) (q := ...)` at every `scaled_gap_mul` call.
  - Replaces `field_simp [hp.ne'] <;> ring` with `field_simp [hp.ne']`.
  - Uses `linarith only [...]` throughout and factors out tail-state-free `step_or_lonely` (reused by `actual_step_at_no_first_clear` and by the generalized `f`-selected and beyond-first-window followups).
- **`ZCodeTailKOneActiveDec4CasesV2.lean`** (6 theorems, all `#print axioms`):
  - Rebound to `ZCodeTailKOneActiveDec4CoreV2`.
  - Proactively applies the exact same explicit `(a := ...) (b := ...) (p := ...) (q := ...)` + pre-typed ratio (`hcb1, hfb1, hxb1, hxc1, hcMP'`) fix to **every** `scaled_gap_mul` and `speed_ratio_from_interval` call.
  - Preserves all mathematics, statements, and `#print axioms` footprints verbatim.
- **`ZCodeTailKOneActiveDec4JoinV2.lean`** (2 theorems, all `#print axioms`):
  - Rebound to `ZCodeTailKOneActiveDec4CoreV2` and `ZCodeTailKOneActiveDec4CasesV2`.
  - Preserves both `actual_prefix_one_active_K_join` and `normalized_prefix_one_active_K_join` verbatim.
