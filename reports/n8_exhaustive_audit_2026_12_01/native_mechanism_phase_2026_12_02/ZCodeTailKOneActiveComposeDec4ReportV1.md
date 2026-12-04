# RW1-K-ONE-ACTIVE: Producer-to-Consumer Composition (`CasesV2` → `BeyondW1Dec4V1`) Report

Rules: 1, 7, 8, 13, 15, 16, 18, 22.

## 1. Mandatory Drift-Gate Contract

1. **Remaining-work item:** Actual Remaining Work v4, **Item 1** (`RW1-K-ONE-ACTIVE`): producer-to-consumer composition connecting the checked `CasesV2` actual `COnlyKOutcome` leaves A1/A2/A3 (and `FOnlyKOutcome`) to the checked `BeyondW1Dec4V1` endpoint resolutions, while carrying every actual `IsMove` witness along an explicit `ActualMoveChain`.
2. **Exact actual cascade state and hypotheses:**
   - **Direct `CasesV2` consumer (`c_only_outcome_composes_beyond_w1`):** consumes `ZCodeTailKOneActiveDec4CasesV2.COnlyKOutcome ds b c f x K r` + source `hmK : IsMove ds K (nextOpening r K)` + actual `H → J(x) → K(b)` opening identities and base ratios (`19 < b`, `19/3 < c`, `3c < b`, `7f < 3c`, `3x < b`, `7x < 3c`). **Zero fresh endpoint profiles supplied.**
   - **Raw-prefix composed join (`actual_prefix_one_active_K_composed_join`)** and **normalized-image adapter (`normalized_prefix_one_active_K_composed_join`):** start from the exact raw `B…H → J(x) → K(b)` prefix of `TailReturningBRollingDec3EntryV5.actual_prefix_qb_resolves_at_K` (`NoFirstClear ds`, `∀ u ∈ ds, 1 ≤ u`), producing the same `q, K, r` witnesses.
3. **Forced moves, clearances, and traversal vs. local-clearance distinction:**
   - **Explicit traversal object (`ActualMoveChain ds P Q`):** reflexive-transitive closure of `IsMove ds`, cleanly separating **actual cascade traversal** (`ActualMoveChain ds K Q`) from **local endpoint clearance** (`¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2`, `¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2`).
   - **Source `IsMove` witnesses carried everywhere (resolving reviewer note):**
     - `beyond_w1_c_then_b_with_source_move` consumes `IsMove ds U (nextOpening c U)` and pairs it with `BeyondW1Dec4V1.beyond_w1_c_then_b_step` to carry `IsMove ds U M` and (when `b` wins at `M`) `IsMove ds M N`, retaining `(1 ∈ ds → M ≤ 7/8)`.
     - **Leaf A1 (`compose_leaf_A1_with_moves`):** derives `f * P = Nf + 1/8` and `x * (P - J) < 113/336` directly from `hwfM, hP, h12` + `hxJM < 4/21`; calls checked `leaf_A1_resolves_beyond_w1`; carries `IsMove ds P M2` (from `CasesV2`'s `hmPc`) and `IsMove ds M2 N2` along `K → M → P → M2 (→ N2)`.
     - **Leaf A2 (`compose_leaf_A2_with_moves`):** derives `f * P = Nf + 1/8`, `f * (N' - P) < 1/28`, and `x * (N' - J) < 141/336` directly from `hwfM, hP, hwbP, hN', h12` + `hxJM < 4/21`; calls checked `leaf_A2_resolves_beyond_w1`; carries `IsMove ds N' M2` (from `CasesV2`'s `hmN'c`) and `IsMove ds M2 N2` along `K → M → P → N' → M2 (→ N2)`.
     - **Leaf A3 (`compose_leaf_A3_with_moves`):** derives `f * P' = Nf + 1/8` and `x * (P' - J) < 100/231` directly from `hwbM, hN, hwfN, hP', h11` + `hxJM < 4/21`; consumes and carries `CasesV2`'s actual `hmt : IsMove ds P' (nextOpening t P')`:
       - `t = c`: carries `P' → M2 (→ N2)` via `beyond_w1_c_then_b_with_source_move`;
       - `t = b`: carries `P' → N'` via `hmP'N'`, resolves at `N'` (`< 2225/2508`), or on `u = c` at `N'` carries `N' → M3 (→ N3)` via `beyond_w1_c_then_b_with_source_move` (`< 2357/2508 < 9/8`).
     - **`f`-only-active (`f_only_outcome_yields_actual_traversal`):** carries every `IsMove` edge of `CasesV2.FOnlyKOutcome` into `ActualMoveChain ds K Q` (`Q < 7/8`) ending in `CasesV2.GenuineOutsiderAt ds b c f x Q u`.
   - **Unified terminal outcome (`BeyondW1ResolvedAt`):** every branch of `COnlyKOutcome` reaches an actual `Q ∈ [K, 2357/2508) ⊂ (1/8, 9/8)` via `ActualMoveChain ds K Q` where:
     1. `LonelyAt ds Q` (positive isolation), OR
     2. `GenuineOutsiderAtAny ds b c f x Q u` (`u ∈ ds \ {1, b, c, f, x}`, `InWay u Q`, `IsMove ds Q (nextOpening u Q)`), OR
     3. `AnchorReturnAt ds Q` (`7/8 < Q < 9/8 ∧ InWay 1 Q ∧ IsMove ds Q (9/8)`).
4. **Paid reuse and consumer connection:**
   - Imports **only** already-checked `exit_code = 0` modules: `ZCodeTailKOneActiveDec4CoreV2` (14 std-3), `ZCodeTailKOneActiveDec4CasesV2` (6 std-3), `ZCodeTailKOneActiveBeyondW1Dec4V1` (8 std-3), `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailFreshOutsiderRollingDec3EntryV4`.
   - `ZCodeTailKFSelectedGeneralDec4V1` is already integrated in `IntegratedNativeResultsV34`.
   - Operates at the normalized disparity-image level; explicit physical arrangement/`d_min`/normalized-image/time-rescale lift and global assembly remain separate.
5. **Explicit remaining complements (no overclaiming):**
   - `ZCodeTailKOneActiveComposeDec4V1.lean` (11 theorems, all `#print axioms`) is `[OWED]` root serial Lean verification and independent math/FRAME review prior to credit.
   - **Post-`9/8` anchor-`1` continuation:** when `AnchorReturnAt ds Q` fires (`IsMove ds Q (9/8)`), the actual continuation from `9/8` (where `¬InWay 1 (9/8)`) remains explicitly unresolved.
   - **Post-outsider continuation:** subsequent interaction of any newly forced genuine outsider `u ∈ ds \ {1, b, c, f, x}` (and the remaining 6th/7th disparity readers) remains open.
   - **Other branches:** both-active-at-`K` continuations (beyond integrated `Common30`/`Common31`/`Common34`), `q ≠ b` at `J`, `b` clear at `J`, earlier prefix alternatives, and global physical `n = 8` assembly remain open.
   - **Preservation:** All previously submitted V1, V2, General, and BeyondW1 artifacts remain completely unchanged.
