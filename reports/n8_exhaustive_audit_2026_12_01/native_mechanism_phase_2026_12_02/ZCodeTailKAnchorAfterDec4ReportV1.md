# RW1-ANCHOR-RETURN-AFTER-A-LEAVES: Exact Continuation After `AnchorReturnAt ds Q` (`IsMove ds Q (9/8)`)

Rules: 1, 5, 6, 7, 8, 13, 15, 16, 18, 22.

## 1. Mandatory Drift-Gate Contract

1. **Remaining-work item:** Actual Remaining Work v4, **Item 1** (`RW1-ANCHOR-RETURN-AFTER-A-LEAVES`): continuing the actual A1/A2/A3 route from `ZCodeTailKOneActiveDec4CasesV2` / `BeyondW1Dec4V1` / `ComposeDec4V1` after `AnchorReturnAt ds Q` (`7/8 < Q < 2357/2508 < 9/8`, `InWay 1 Q`, `IsMove ds Q (9/8)`).
2. **Exact actual cascade state and hypotheses:**
   - Starts from the exact producer leaf bounds (`1/8 < K ≤ Q`, `7/8 < Q < 2357/2508`, `19 < b`, `19/3 < c`, `∀ u ∈ ds, 1 ≤ u`, `InWay 1 Q`, `IsMove ds Q (9/8)`), plus producer own-opening phase identities (`x * J = N_x + 1/8`, etc.), and in the normalized adapter `g : Fin 7 → ℝ` with `g 0 = 1`, `Monotone g`, `¬SavedBandClearPoint g`.
   - **Physical reading (Rule 5):** Reader `1` is the normalized `d_min`-scaled slowest disparity (`d_min / d_min = 1`), **NOT** a stationary physical runner. Physical per-subject application retains positive distinct arrangement speeds, subject, `d_min`, normalized-image equality, and time rescaling.
3. **Forced moves, clearances, and mechanism classification (same mechanism at shifted phase!):**
   - **No new bespoke mechanism type:** Moving through anchor `1`'s own opening at `9/8 = 1 + 1/8` is the **exact same** slowest-disparity own-opening mechanism at shifted integer label `k = 1` (`anchor_label_window` and `anchor_clear_label_window` hold uniformly for every `k : ℤ`), opening the next full anchor clear window `[9/8, 15/8]` (width `3/4`, identical to `[1/8, 7/8]`) and placing the next anchor return window at `(15/8, 17/8)` with exact opening `17/8`.
   - **Exact anchor-step lap ledger (`Q → 9/8`, `δ = 9/8 - Q ∈ (929/5016, 1/4)`):**
     - **`c` completes strictly more than 1 full lap:** `c · δ > (19/3) · (929/5016) = 17651/15048 > 1`.
     - **`b` completes strictly more than 3 full laps:** `b · δ > 19 · (929/5016) = 17651/5016 > 3`.
     - **`f` and `x`:** have no fixed upper bound (`7f < 3c`, `7x < 3c`), so `f · δ` and `x · δ` can exceed `3/4` or multiple laps. **No old reader (`b, c, f, x`) is claimed clear at `9/8` without an exact phase proof** (`x_phase_ledger_at_anchor_opening` records the exact integer-label identity `x · (9/8) = N_x + 1/8 + x · (Q - J) + x · (9/8 - Q)` and conditional clearance `x · (9/8 - J) < 3/4 → ¬InWay x (9/8)`).
     - **Active-at-both-`Q`-and-`9/8` law (`active_at_Q_and_9_8_forces_gt_3`):** by paid `TailThirdHandover.returned_second_excludes_first`, any reader `w ∈ ds` active at BOTH `Q` and `9/8` satisfies `3 < w` and keeps anchor `1` clear at `nextOpening w (9/8)`.
     - **Tie-retaining maximum transfer at `Q`:** every `w ∈ ds` active at `Q` satisfies `nextOpening w Q ≤ 9/8`.
   - **Next actual step at `9/8`:**
     - **Tail-state-free (`anchor_step_or_isolation` / `anchor_return_continues_after_leaves`):** either `LonelyAt ds (9/8)` (positive isolation!), or an actual non-anchor reader `v ∈ ds` (`v ≠ 1`) is selected at `9/8` with `9/8 < nextOpening v (9/8) < 11/8`, and both `v` and `1` clear at `nextOpening v (9/8)`.
     - **Normalized tail (`¬SavedBandClearPoint g` ⇒ `NoSecondClear ds`, `second_window_forced_three_handovers` & `anchor_return_normalized_second_window_continuation`):** `¬SavedBandClearPoint g` ALREADY excludes `[9/8, 15/8]` (`R ∈ [9, 15]`). Therefore the **exact paid `ComparableTailFirstMoves` + `TailThirdHandover` three-handover mechanism re-fires verbatim on the shifted window `(9/8, 15/8)`**, forcing three consecutive actual non-anchor moves `9/8 → V_1 → V_2 → V_3` with `9/8 < V_1 < 11/8`, `V_1 < V_2 < 13/8`, `V_2 < V_3 < 15/8`, `¬InWay 1 V_i`, `InWay v_2 (9/8) → 3 v_1 < v_2 ∧ ¬InWay v_1 V_2 ∧ v_3 ≠ v_1`, and either `v_3 ∉ {v_1, v_2}` or `v_3 = v_1` with `3 v_2 < v_1`, `¬InWay v_2 (9/8)`, and exact late-fresh phase `K_0 + 19/24 < v_2 · (9/8) ≤ K_0 + 7/8`, `|v_2 · V_1 - (K_0 + 1)| < 1/8`.
4. **Paid reuse and consumer connection:**
   - Imports **only** already-checked `exit_code = 0` modules: `ZCodeTailKOneActiveDec4CoreV2` (Common34), `ZCodeTailKOneActiveBeyondW1Dec4V1` (checked exit 0), and `TailThirdHandoverV2` (accepted). Does **not** depend on pending `ComposeDec4V1`, so root can check it immediately in parallel/serial order.
   - Reuses paid `TailThirdHandover.returned_second_excludes_first`, `ComparableTailFirstMoves.SavedBandClearPoint`, `CoreV2.{own_opening_phase, own_opening_return, scaled_gap_mul, speed_ratio_from_interval, clear_after_own_exit, actual_max_opening, step_or_lonely}`, and `BeyondW1Dec4V1.anchor_one_inWay_and_nextOpening`.
5. **Rule-22 classification & explicit remaining complements:**
   - **(i) Distinguishing feature:** The A1/A2/A3 anchor-return branch reaches `9/8` with fast old readers having completed whole laps (`c · δ > 1`, `b · δ > 3`) and `f, x` unconstrained above, so old-reader identity at `9/8` is not fixed by `Q`-clearance alone.
   - **(ii) Actual forcing:** Anchor `1`'s own opening at `9/8` forces either positive isolation `LonelyAt ds (9/8)` or (under `¬SavedBandClearPoint g`) three consecutive non-anchor handovers inside `(9/8, 15/8)` obeying the exact shifted `TailThirdHandover` third-setter split.
   - **(iii) Same/different mechanism:** **Same native mechanism** (`ComparableTailFirstMoves` + `TailThirdHandover` three-handover engine) at shifted anchor-cycle phase `k = 1` (`1/8 → 9/8`), **not** a new bespoke type.
   - **Explicit unresolved complement (lack of contradiction ≠ feasibility):**
     - Identifying whether `(v_1, v_2, v_3)` at `9/8` involve re-entered `{b, c, f, x}` or new outsiders (cannot assume `{b, c, f, x}` clear at `9/8` without exact phase proof).
     - Subsequent continuation beyond `V_3 < 15/8` (including any later arrival in the `k = 2` anchor return window `(15/8, 17/8)` → `17/8`, which lies outside `SavedBandClearPoint`'s `[1, 15]/8` range).
     - Explicit physical arrangement / subject / `d_min` / normalized-image / time-rescale join and unconditional physical `n = 8` assembly.
     - Status `[OWED]` root serial Lean verification and independent math/FRAME review prior to credit.

## 2. Delivered Frozen Artifacts

All under `reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02/` (all previously submitted V1/V2/General/BeyondW1/ComposeV1 files preserved completely unchanged):
1. `ZCodeTailKAnchorAfterDec4V1.lean` (17 theorems, all `#print axioms`, zero `sorry`/`admit`/new axioms, no `import ` lines in docstrings)
2. `ZCodeTailKAnchorAfterDec4ReportV1.md` (this report)
3. `ZCodeTailKAnchorAfterDec4CheckpointFinalV1.txt` (final checkpoint with exact SHA-256 hashes)
