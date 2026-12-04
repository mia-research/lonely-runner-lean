# RW1-K-ONE-ACTIVE: Exact Symbolic Derivation, Lean Modules, and Scope/Handoff Report

Rules: 1, 5, 7, 8, 9, 13, 15, 16, 18, 22.

## 1. Mandatory Drift-Gate Contract

1. **Remaining-work item:** Actual Remaining Work v4, **Item 1** (`RW1-K-ONE-ACTIVE`): continuing the actual comparable-tail prefix from `TailReturningBRollingDec3EntryV5` / `TailKFreshReaderRollingDec3JoinV6` in the `q = b`, `K = nextOpening b J` branch where **exactly one** of `c` and `f` is active at `K`.
2. **Exact actual cascade state and hypotheses:** Exact raw-prefix hypotheses of `TailReturningBRollingDec3EntryV5.actual_prefix_qb_resolves_at_K` (`ds : Finset ℝ`, `NoFirstClear ds`, `∀ u ∈ ds, 1 ≤ u`, `b, c, f, x ∈ ds`, `x ∉ {1, b, c, f}`, `19 < b`, `19/3 < c`, `3c < b`, `1/8 < E < 1/3`, actual move chain `1/8 → B(b) → C(c) → D(b) → E(f) → F(b) → G(c) → H(b) → J(x)` with `¬InWay f C`, `¬InWay c E`, `InWay b J`, and `q = b` selected at `J` giving `K = nextOpening b J`). Normalized-image adapter also connects `g : Fin 7 → ℝ` (`g 0 = 1`, `Monotone g`, `¬SavedBandClearPoint g`). No stationary-runner convention; positive distinct physical speeds preserved outside normalized disparity ties.
3. **Forced moves, clearances, and mechanism applicability derived:**
   - **Producer-clean speed separations (no both-active borrowing):**
     - `7f < 3c` and `3f < b` come from the earlier raw `B→C→D→E→F` history via paid `TailFreshAtEGapRatioDec3V3.actual_event_ratios` (independent of `K`).
     - `3x < b` comes from the raw `G→H→J` history via paid `TailFreshOutsiderRollingDec3EntryV4.actual_bcf_history_b_return_forces_late_x` (independent of `K`).
     - **`c`-only-active (`InWay c K ∧ ¬InWay f K`):** derives `¬InWay c H` and **`7x < 3c`** from `c`'s own opening at `G` and `InWay c K` alone (`15x < 7f` is **not** assumed or transferred).
     - **`f`-only-active (`¬InWay c K ∧ InWay f K`):** derives `¬InWay f H` and **`15x < 7f`** from `f`'s own opening at `E`, raw-prefix `7f < 3c`, `3c < b`, and `InWay f K` alone; transitivity with raw-prefix `7f < 3c` then yields **`5x < c`** (strictly stronger than `7x < 3c`, without using `InWay c K`).
   - **Active-only weak maximum comparisons (ties retained):**
     - `c`-only-active: `nextOpening c K ≤ nextOpening r K` only (excludes clear `f`).
     - `f`-only-active: `nextOpening f K ≤ nextOpening r K` only (excludes clear `c`).
   - **`f`-only-active complete resolution (`FOnlyKOutcome`):** **Every** actual continuation forces a genuine outsider `u ∈ ds \ {1, b, c, f, x}` at an actual opening `P ∈ [K, 321/380) ⊂ (1/8, 7/8)` — including when `c` was clear at `L` and freshly re-enters across `k + 7/8` at `N = nextOpening b L`.
   - **`c`-only-active forced continuation (`COnlyKOutcome`):** Forces a genuine outsider `u ∈ ds \ {1, b, c, f, x}` at `K`, `M = nextOpening c K`, `N = nextOpening b M`, `P = nextOpening f M`, `N' = nextOpening b P`, or `P' = nextOpening f N`, except on three explicit fresh-`f`-selected leaves documented under Rule 22 below.
4. **Paid reuse and physical/consumer connection:**
   - Reuses paid `TailReturningBRollingDec3EntryV5.actual_prefix_qb_resolves_at_K`, `TailFreshAtEGapRatioDec3V3.actual_event_ratios`, `TailFreshOutsiderRollingDec3EntryV4.actual_bcf_history_b_return_forces_late_x`, `TailReturningBRollingDec3V4.{clear_reader_fresh_face, active_reader_at_J_clears_at_K}`, `TailKFreshReaderRollingDec3V8.actual_HJK_endpoint_bound`, and `ComparableTailFirstMovesV1.saved_noBand_supplies_first_clear_exclusion`.
   - **Consumer / physical connection:** Operates at the normalized disparity-image level `ds = Finset.univ.image g` under `NoFirstClear ds` (from `¬SavedBandClearPoint g`). Connecting to physical per-subject `Isolation` / `CascadeFixes` requires the explicit arrangement, subject, `d_min`, normalized-image equality, and time-rescaling join (`H1PhysicalAdapterV2` / `Root1PhysicalTransportDec4V1` pattern) together with discharging all remaining tail branches; this module does **not** claim universal tail or physical `n = 8` closure.
5. **Remaining premises and exceptions:** Explicitly listed in Sections 4 and 5 below.

---

## 2. Exact Symbolic Derivation

All bounds below are exact rational local opening-gap bounds attached to named actual openings (`s · (V - U) < 1/4` for `V = nextOpening s U`); no global move/time/termination budget, density, coverage, or uniform clearance-margin floor is used.

From the raw prefix (`E < 1/3`, `19 < b`, `19/3 < c`, `3c < b`, `7f < 3c`, `3x < b`, `1 ≤ x`):
- `1/8 < H < 91/228` (`1/3 + 1/76 + 3/76 + 1/76 = 91/228`),
- `1/8 < J < 37/57`, `x · J = N_x + 1/8`,
- `1/8 < K < 2869/4332 = 151/228` (`actual_HJK_endpoint_bound`), `¬InWay b K`, `¬InWay x K`, `¬InWay 1 K`, `x · (K - J) < 1/12`.

### 2.1 Case B: Only `f` Active at `K` (`¬InWay c K ∧ InWay f K`) — Complete Outsider Forcing

1. **Speed separation from `InWay f K` alone:**
   - `f · E = N_f + 1/8`, `f · (H - E) < 1/28 + 3/28 + 1/28 = 5/28` (so `¬InWay f H`), `f · (K - J) < 1/28`.
   - `InWay f K` gives `f · (K - E) > 3/4` (`own_opening_return`), so `f · (J - H) > 3/4 - 6/28 = 15/28`.
   - With `x · (J - H) < 1/4`, this forces **`15x < 7f`**.
   - Transitivity with raw-prefix `7f < 3c` gives `15x < 3c`, i.e. **`5x < c`** (hence `15/7 < f` from `1 ≤ x`).
2. **Actual selector `r` at `K`:** `nextOpening f K ≤ nextOpening r K` (active-only weak max).
   - **`r ≠ f`:** since `1, b, c, x` are clear at `K`, `r ∉ {1, b, c, f, x}` — **genuine outsider at `K`**.
   - **`r = f`, `L = nextOpening f K`:** `L - K < 1/(4f) < 7/60`, so `1/8 < L < 151/228 + 7/60 = 74/95 < 7/8`.
     - Clear at `L`: `f` (own opening), `1` (`L ∈ (1/8, 7/8)`), `x` (`x · (L - J) < 1/12 + 7/60 = 1/5 < 3/4`).
     - Note: because `¬InWay c K`, `c` may freshly enter at `L` (`InWay c L` does **not** force `3f < c` here).
     - Actual selector `q` at `L` satisfies `q ∉ {1, f, x}`:
       - **`q ≠ b ∧ q ≠ c`:** **genuine outsider at `L`**.
       - **`q = c`, `M = nextOpening c L`:** `M - L < 3/76`, so `1/8 < M < 74/95 + 3/76 = 311/380 < 7/8`.
         - Clear at `M`: `c` (own), `1`, `f` (`f · (M - L) < 3/28 < 3/4`), `x` (`x · (M - J) < 1/5 + 1/20 = 1/4 < 3/4` using `5x < c`).
         - Actual selector `s` at `M` satisfies `s ∉ {1, c, f, x}`:
           - **`s ≠ b`:** **genuine outsider at `M`**.
           - **`s = b`, `N = nextOpening b M`:** `1/8 < N < 311/380 + 1/76 = 79/95 < 7/8`. Clear at `N`: **all five** `{1, b, c, f, x}` (`c · (N - M) < 1/12`, `f · (N - L) < 3/28 + 1/28 = 1/7`, `x · (N - J) < 1/4 + 1/12 = 1/3`) ⇒ **genuine outsider `t` at `N`**.
       - **`q = b`, `N = nextOpening b L`:** `1/8 < N < 74/95 + 1/76 = 301/380 < 7/8`.
         - Clear at `N`: `b` (own), `1`, `f` (`f · (N - L) < 1/28`), `x` (`x · (N - J) < 1/5 + 1/12 = 17/60`).
         - Source-active exclusion: if `InWay c L` (both `b, c` active at `L`), `active_reader_at_J_clears_at_K` (`c < 3b`) forces `¬InWay c N`.
         - Actual selector `s` at `N` satisfies `s ∉ {1, b, f, x}`:
           - **`s ≠ c`:** **genuine outsider at `N`** (automatically discharges `¬InWay c N`, including the whole `InWay c L` case).
           - **`s = c` (honest fresh `c` re-entry through `k + 7/8`):** forces `¬InWay c L` and `FreshEntryFace c L N` (`c · (N - L) < 1/12`). Advancing to `M_2 = nextOpening c N`: `1/8 < M_2 < 301/380 + 3/76 = 79/95 < 7/8`.
             - Clear at `M_2`: `c` (own), `1`, `f` (`f · (M_2 - L) < 1/28 + 3/28 = 1/7`), `x` (`x · (M_2 - J) < 17/60 + 1/20 = 1/3`).
             - Actual selector `t` at `M_2` satisfies `t ∉ {1, c, f, x}`:
               - **`t ≠ b`:** **genuine outsider at `M_2`**.
               - **`t = b`, `N_2 = nextOpening b M_2`:** `1/8 < N_2 < 79/95 + 1/76 = 321/380 < 7/8`. Clear at `N_2`: **all five** `{1, b, c, f, x}` (`c · (N_2 - M_2) < 1/12`, `f · (N_2 - L) < 5/28`, `x · (N_2 - J) < 5/12`) ⇒ **genuine outsider `u` at `N_2`**.

**Result for Case B:** Every single branch of `¬InWay c K ∧ InWay f K` reaches an explicit genuine outsider `u ∈ ds \ {1, b, c, f, x}` along an actual `IsMove` chain inside `(1/8, 321/380)`. No unresolved subcase remains inside Case B prior to outsider interaction.

### 2.2 Case A: Only `c` Active at `K` (`InWay c K ∧ ¬InWay f K`) — Forced Continuation

1. **Speed separation from `InWay c K` alone:**
   - `c · G = N_c + 1/8`, `c · (H - G) < 1/12` (so `¬InWay c H`), `c · (K - J) < 1/12`.
   - `InWay c K` gives `c · (K - G) > 3/4`, so `c · (J - H) > 7/12`. With `x · (J - H) < 1/4`, this forces **`7x < 3c`**.
   - `15x < 7f` is **not** available (`f` is clear at `K`).
2. **Actual selector `r` at `K`:** `nextOpening c K ≤ nextOpening r K` (active-only weak max).
   - **`r ≠ c`:** since `1, b, f, x` are clear at `K`, **genuine outsider at `K`**.
   - **`r = c`, `M = nextOpening c K`:** `M - K < 3/76` (from `19/3 < c`), so `1/8 < M < 151/228 + 3/76 = 40/57 < 7/8`.
     - Clear at `M`: `c` (own), `1`, `x` (`x · (M - J) < 1/12 + 3/28 = 4/21 < 3/4`).
     - Honest fresh-`f` profile at `M` (since `¬InWay f K`, `returned_second_excludes_first` does **not** apply to `f` at `K → M`):
       - Either `¬InWay f M`, OR `InWay f M` with `FreshEntryFace f K M` (`f · (M - K) < 3/28`) **and** full-history separation **`12x < 7f`** (`f · (M - E) > 3/4`, non-`HJ` sum `< 5/28 + 1/28 + 3/28 = 9/28` ⇒ `f · (J - H) > 12/28`).
     - Actual selector `q` at `M` satisfies `q ∉ {1, c, x}`:
       - **`q ≠ b ∧ q ≠ f`:** **genuine outsider at `M`**.
       - **`q = b`, `N = nextOpening b M`:** `1/8 < N < 40/57 + 1/76 = 163/228 < 7/8`.
         - Clear at `N`: `b` (own), `1`, `c` (`c · (N - M) < 1/12`), `x` (`x · (N - J) < 4/21 + 1/12 = 23/84 < 3/4`).
         - Source-active exclusion: if `InWay f M` (both `b, f` active at `M`), `active_reader_at_J_clears_at_K` (`f < 3b`) forces `¬InWay f N`.
         - Actual selector `s` at `N` satisfies `s ∉ {1, b, c, x}`:
           - **`s ≠ f`:** **genuine outsider at `N`** (automatically discharges `¬InWay f N`, including the whole `InWay f M` case).
           - **`s = f` (Exception Leaf A3):** forces `¬InWay f M`, `FreshEntryFace f M N` (`f · (N - M) < 1/28`), and full-history **`11x < 7f`** (`f · (N - E) > 3/4`, non-`HJ` sum `< 10/28` ⇒ `f · (J - H) > 11/28`). Continuing to `P' = nextOpening f N`: `P' - N < 7/44`, so `1/8 < P' < 163/228 + 7/44 = 548/627 < 7/8`; clear at `P'`: `f, x, 1` (`x · (P' - J) < 23/84 + 7/44 = 100/231 < 3/4`), and `¬InWay c P' ∨ 8f < 3c`; actual selector `t` at `P'` is either a **genuine outsider**, or `t = b`, or `t = c` with `8f < 3c`.
       - **`q = f` (requires fresh `InWay f M`, `12x < 7f`), `P = nextOpening f M`:** `P - M < 7/48`, so `1/8 < P < 40/57 + 7/48 = 773/912 < 7/8`.
         - Clear at `P`: `f` (own), `1`, `x` (`x · (P - J) < 4/21 + 7/48 = 113/336 < 3/4`).
         - `c` at `P`: `¬InWay c P ∨ 3f < c` (from `c · M = N_c' + 1/8` and `f · (P - M) < 1/4`).
         - Actual selector `s` at `P` satisfies `s ∉ {1, f, x}`:
           - **`s ≠ b ∧ s ≠ c`:** **genuine outsider at `P`**.
           - **`s = c` (Exception Leaf A1):** forces `InWay c P` and **`3f < c`**.
           - **`s = b`, `N' = nextOpening b P`:** `1/8 < N' < 773/912 + 1/76 = 785/912 < 7/8`.
             - Clear at `N'`: `b` (own), `1`, `f` (`f · (N' - P) < 1/28`), `x` (`x · (N' - J) < 113/336 + 1/12 = 141/336 < 3/4`).
             - Source-active exclusion: if `InWay c P` (both `b, c` active at `P`), `active_reader_at_J_clears_at_K` forces `¬InWay c N'`.
             - Actual selector `t` at `N'` satisfies `t ∉ {1, b, f, x}`:
               - **`t ≠ c`:** **genuine outsider at `N'`** (discharges `¬InWay c N'`, including the entire `s = b ∧ InWay c P` case!).
               - **`t = c` (Exception Leaf A2):** forces `¬InWay c P`, `FreshEntryFace c P N'` (`c · (N' - P) < 1/12`), and **`8f < 3c`** (`c · (N' - M) > 3/4` minus `c · (N' - P) < 1/12` gives `c · (P - M) > 2/3` against `f · (P - M) < 1/4`).

---

## 3. Rule-22 Classification of Remaining Case-A Exception Leaves

Every non-outsider leaf in Case A (`InWay c K ∧ ¬InWay f K`) is explicitly understood as follows:

| Leaf | (i) Distinguishing feature | (ii) What forces it / why it stops here | (iii) Same or different mechanism |
|---|---|---|---|
| **A1** (`K→M(c)→P(f)`, `s = c` at `P`) | `f` clear at `K` freshly enters at `M` (`12x < 7f`), is selected at `M`, and `c` returns at `P` (`3f < c`). | Slower `f` (`7f < 3c`) allows `c` to advance `> 3/4` lap during `M → P`; `P < 773/912`, so a further `c`-step (`< 3/76 = 36/912`) can reach `809/912 > 7/8`, crossing the `NoFirstClear` boundary under coarse `E < 1/3`. | **Same mechanism** as `RW1-K-F-SELECTED-C-RETURN` (`f` selected with returning `c` on `3f < c`), shifted by one `c`-opening `K→M` with `12x < 7f` in place of `15x < 7f`. |
| **A2** (`K→M(c)→P(f)→N'(b)`, `t = c` at `N'`) | Fresh `f` at `M` (`12x < 7f`), `c` clear at `P`, `b` selected at `P`, then `c` freshly re-enters at `N'` (`FreshEntryFace c P N'`, `8f < 3c`). | `N' < 785/912`, so `nextOpening c N'` (`+ 36/912`) can reach `821/912 > 7/8` under `E < 1/3`. | **Same mechanism** as fresh-`c` re-entry at `b`-return in Case B (`L→N(b)→M_2(c)`) and `RW1-K-F-SELECTED-C-CLEAR`, except `N'` starts later (`785/912` vs `301/380`), pushing `M_2` past `7/8`. |
| **A3** (`K→M(c)→N(b)→P'(f)`, `t ∈ {b, c}` at `P'`) | `f` clear at both `K` and `M`, freshly enters at `N` (`11x < 7f`), is selected at `N`, reaching `P' < 548/627` with `t = b` or `t = c` (`8f < 3c`). | `548/627 ≈ 0.8740 < 7/8 = 0.875`, so even one `b`-step (`1/76`) exceeds `7/8` under `E < 1/3`. | **Same mechanism** as an `f`-opening after `c` and `b` exits (`11x < 7f`, `¬InWay c P' ∨ 8f < 3c`), hitting the local `E < 1/3` endpoint ceiling of `NoFirstClear`. |

Note: If a sharper upstream bound on `E` (below `1/3`) is supplied from the `B→C→D→E` prefix, Leaves A2 and A3 (`t = b`) inherit the exact same `c→b` outsider closure as Case B; Leaf A1 shares the `3f < c` returning-`c` mechanism being analyzed in `RW1-K-F-SELECTED-C-RETURN`.

---

## 4. Delivered Report-Only Lean Modules (Unchecked — Ready for Root Serial Check)

All three files are new uniquely versioned artifacts under `reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02/`. No compiler/Lean commands were run; every theorem and helper has `#print axioms`; zero `sorry`/`admit`/new axioms; no `import ` lines in docstrings; no active proof/data/manifest/SQLite edits or commits.

Serial check order for root:
1. **`ZCodeTailKOneActiveDec4CoreV1.lean`** (13 theorems, all `#print axioms`):
   - Imports only accepted `Fresh.Cascade`, `Fresh.Localisation`, `ComparableTailFirstMovesV1`.
   - Local travel, clearance, active-only max, and single-active speed separations (`actual_history_c_active_K_separates_x`, `actual_history_f_active_K_separates_x`, `actual_history_f_fresh_at_M_separates_x`, `actual_history_f_fresh_at_N_separates_x`).
2. **`ZCodeTailKOneActiveDec4CasesV1.lean`** (6 theorems, all `#print axioms`):
   - Imports `ZCodeTailKOneActiveDec4CoreV1` plus accepted `TailKFreshReaderRollingDec3V8`, `TailReturningBRollingDec3V4`, `TailThirdHandoverV2`.
   - `f_only_active_K_forces_outsider` + `f_only_K_outcome_yields_outsider` (complete outsider forcing for `¬InWay c K ∧ InWay f K`) and `c_only_active_K_continues` (exact continuation for `InWay c K ∧ ¬InWay f K`).
3. **`ZCodeTailKOneActiveDec4JoinV1.lean`** (2 theorems, all `#print axioms`):
   - Imports `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `ZCodeTailKOneActiveDec4CoreV1`, `ZCodeTailKOneActiveDec4CasesV1`.
   - `actual_prefix_one_active_K_join` (same raw `B…H→J(x)→K(b)` prefix hypotheses and same `q, K, r` witnesses as `TailKFreshReaderRollingDec3JoinV6`) and `normalized_prefix_one_active_K_join` (adapter from `g : Fin 7 → ℝ`, `g 0 = 1`, `Monotone g`, `¬SavedBandClearPoint g`).

---

## 5. Explicit Remaining Complements (Do Not Overclaim)

- **Status grade:** `[P]` symbolic derivations and `[OWED]` Lean serial checking + independent mathematical/FRAME review by root/reviewer before credit.
- **Inside `RW1-K-ONE-ACTIVE`:** Case B (`f`-only-active) closes completely to a genuine outsider `u ∉ {1, b, c, f, x}`; Case A (`c`-only-active) leaves Leaves A1, A2, A3 explicit as classified above.
- **Outside `RW1-K-ONE-ACTIVE`:**
  - Subsequent interaction of the newly forced genuine outsider `u ∈ ds \ {1, b, c, f, x}` (and the remaining 6th/7th disparity readers) toward `CascadeFixes` / a paid recovery profile.
  - Both-active-at-`K` branches (`RW1-K-C-SELECTED`, `RW1-K-F-SELECTED-C-CLEAR`, `RW1-K-F-SELECTED-C-RETURN`, owned by H1/Claude).
  - `q ≠ b` at `J`, `b` clear at `J`, and earlier prefix alternatives.
  - Explicit physical arrangement / subject / `d_min` / normalized-image / time-rescale join and universal `n = 8` assembly.
