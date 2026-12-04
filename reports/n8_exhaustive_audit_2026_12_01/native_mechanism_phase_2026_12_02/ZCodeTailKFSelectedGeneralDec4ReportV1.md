# General `f`-Selected Continuation at `K` and Beyond-First-Window Resolution of Case-A Leaves A1/A2/A3

Rules: 1, 7, 8, 13, 15, 16, 18, 22.

## 1. Mandatory Drift-Gate Contract

1. **Remaining-work item:** Actual Remaining Work v4, **Item 1** (`RW1-K-ONE-ACTIVE` V2 fix + general `f`-selected `K` continuation + Case-A A1/A2/A3 beyond-first-window classification).
2. **Exact actual cascade state and hypotheses:**
   - **General `f`-selected branch (`ZCodeTailKFSelectedGeneralDec4V1`):** raw `B…H → J(x) → K(b)` prefix of `TailReturningBRollingDec3EntryV5` with `q = b` at `J`, `K = nextOpening b J`, `InWay f K`, and `r = f` selected at `K` (`IsMove ds K (nextOpening f K)`). **Neither `¬InWay c K` nor `InWay c K` is assumed.**
   - **Beyond-first-window A1/A2/A3 branch (`ZCodeTailKOneActiveBeyondW1Dec4V1`):** the three Case-A fresh-`f`-selected leaves from `ZCodeTailKOneActiveDec4CasesV2`, continued without demanding `NoFirstClear` past `7/8`.
3. **Forced moves, clearances, and mechanism applicability derived:**
   - **Why `f`-selected `K` unifies all `c`-at-`K` cases:** `7f < 3c` comes from raw `B→C→D→E→F` (`actual_event_ratios`), `3x < b` comes from `G→H→J`, and **`15x < 7f`** depends **only** on `InWay f K` and `f`'s own opening at `E` (`actual_history_f_active_K_separates_x`). Transitivity yields **`5x < c`** in BOTH one-active and both-active `K`! Consequently, the entire `L = nextOpening f K` continuation (including `L → M(c) → N(b)` and `L → N(b) → M_2(c) → N_2(b) < 321/380 < 7/8`) needs zero `¬InWay c K` or `InWay c K` premise and discharges:
     - `f`-only-active (`¬InWay c K ∧ InWay f K`, `r = f`),
     - H1's `c`-clear-at-`L` branch (`InWay c K ∧ InWay f K ∧ ¬InWay c L`) **including honest fresh `c` re-entry across `k + 7/8` at `N = nextOpening b L`**, and
     - Claude's `c`-active-at-`L` branch (`InWay c K ∧ InWay f K ∧ InWay c L`, Common30) without even needing `3f < c` for the outsider/lonely closure.
   - **Why A1/A2/A3 exceeding `7/8` is NOT a mathematical proof gap:** The objective is any positive isolation, not a universal first-window ceiling. Using tail-state-free `step_or_lonely` (`LonelyAt ds Q ∨ actual step`) and exact anchor-`1` tracking (`7/8 < Q < 9/8 → InWay 1 Q ∧ nextOpening 1 Q = 9/8`), **all three** leaves A1, A2, A3 continue cleanly via a single unified `c → b` mechanism (`beyond_w1_c_then_b_step`) strictly below `2357/2508 < 9/8` into:
     1. **`LonelyAt ds Q`** (actual positive isolation), OR
     2. **A genuine outsider `u ∈ ds \ {1, b, c, f, x}`** (`GenuineOutsiderAtAny`), OR
     3. **An actual anchor-`1` return `IsMove ds Q (9/8)`** (`AnchorReturnAt`, `7/8 < Q < 9/8`).
     Furthermore, when `1 ∈ ds` and `7/8 < Q < 9/8`, `anchor_one_excludes_fast_selector` proves that neither `b` nor `c` can beat `nextOpening 1 Q = 9/8`.
4. **Paid reuse and consumer connection:**
   - Imports only `ZCodeTailKOneActiveDec4CoreV2` (the corrected successor dependency chain) plus accepted Common30 dependencies (`TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailReturningBRollingDec3V4`, `TailKFreshReaderRollingDec3V8`).
   - Core theorems (`f_selected_K_general_resolves`, `beyond_w1_c_then_b_step`, `leaf_A1/A2/A3_resolves_beyond_w1`) are completely **tail-state-free** (no `NoFirstClear` premise); `actual_prefix_f_selected_general_join` connects directly to the raw `B…H → J(x) → K(b)` prefix.
   - Physical per-subject isolation still requires the explicit arrangement/`d_min`/normalized-image/time-rescale join and resolution of subsequent outsider / anchor-`1` continuations.
5. **Remaining premises and explicit complements:** Listed in Section 3 below.

---

## 2. Exact Classification of Leaves A1, A2, A3 Under Weaker Producer Bounds (Rule 22)

In Case A (`InWay c K ∧ ¬InWay f K`), `f` was clear at `K`, so we do **not** have `15x < 7f` or `5x < c`; we have the weaker producer bounds:
- `7x < 3c` (from `InWay c K`),
- `12x < 7f` (when `f` freshly enters at `M = nextOpening c K`, Leaves A1 & A2) or `11x < 7f` (when `f` freshly enters at `N = nextOpening b M`, Leaf A3),
- `7f < 3c`, `3c < b`, `3x < b`, `19 < b`, `19/3 < c`.

Despite these weaker producer bounds, **all three leaves reuse the exact same `c → b` clearance mechanism as the general `f`-selected branch**, shifted slightly later so that `M_2` / `N_2` / `M_3` / `N_3` may cross `7/8` while staying strictly below `2357/2508 < 9/8`:

| Leaf | Weaker producer bounds & entry state | Exact beyond-`7/8` travel & clearance | Same/different mechanism & remaining open interaction |
|---|---|---|---|
| **A1** (`K→M(c)→P(f)`, `s = c` at `P`) | `P < 773/912`, `12x < 7f`, `3f < c`, `x·(P-J) < 113/336`. | `M_2 = nextOpening c P < 809/912 < 2324/2508 < 9/8` clears `c, f, x` (`f·(M_2-P) < 3/28`, `x·(M_2-J) < 576/924 < 3/4`); if `b` wins at `M_2`, `N_2 = nextOpening b M_2 < 2357/2508 < 9/8` clears all four `b, c, f, x` (`f·(N_2-P) < 5/28`, `x·(N_2-J) < 653/924 < 3/4`). | **Same `c → b` clearance mechanism** as `RW1-K-F-SELECTED-C-RETURN` / `f_selected_K_general_resolves`. Only new feature is possible **anchor-`1` return** (`7/8 < Q < 9/8`, `IsMove ds Q (9/8)`), left explicitly unresolved after `9/8`. |
| **A2** (`K→M(c)→P(f)→N'(b)`, fresh `t = c` at `N'`) | `N' < 785/912`, `12x < 7f`, `¬InWay c P`, `FreshEntryFace c P N'`, `8f < 3c`, `f·(N'-P) < 1/28`, `x·(N'-J) < 141/336`. | Identical call to `beyond_w1_c_then_b_step` at `U = N'`: `M_2 < 2324/2508` clears `c, f, x`; optional `N_2 < 2357/2508` clears all four `b, c, f, x`. | **Same fresh-`c` `c → b` clearance mechanism** as Case B / H1 fresh-`c`-at-`N`, with the exact same `LonelyAt ∨ outsider ∨ AnchorReturnAt (9/8)` outcome. |
| **A3** (`K→M(c)→N(b)→P'(f)`, `t ∈ {b, c}` at `P'`) | `P' < 548/627`, `11x < 7f`, `x·(P'-J) < 100/231 = 400/924`. | • `t = c`: `beyond_w1_c_then_b_step` at `U = P'` gives `M_2 < 2324/2508`, `N_2 < 2357/2508`.<br>• `t = b`: `N' = nextOpening b P' < 2225/2508` clears `b, f, x` (`f·(N'-P') < 1/28`, `x·(N'-J) < 477/924`); if `c` wins at `N'`, `beyond_w1_c_then_b_step` at `U = N'` gives `M_3 < 2324/2508` and `N_3 < 2357/2508` still keeping `x·(N_3-J) < 653/924 < 3/4`! | **Same `b → c → b` clearance mechanism** as `f_selected_K_general_resolves` (`x` still stays `< 653/924 < 3/4` across all six steps from `J`!). Resolves to `LonelyAt ∨ outsider ∨ AnchorReturnAt (9/8)`. |

**Key structural takeaway:** The `7/8` threshold in V1 was purely the edge of the `NoFirstClear` helper domain, **not** a breakdown of `{b, c, f, x}` clearance. Across A1, A2, and A3, `x` stays strictly below `653/924 < 3/4` and `f` stays strictly below `5/28 < 3/4` all the way through the `b → c → b` closure below `2357/2508 < 9/8`. When `Q` crosses `7/8`, anchor `1` genuinely enters on `(7/8, 9/8)` with exact opening `9/8`, and (when `1 ∈ ds`) immediately dominates any fast `b` or `c` candidate (`nextOpening b Q, nextOpening c Q < 9/8`).

---

## 3. Delivered Modules, Serial Check Order, and Explicit Complements

All V1 artifacts (`CoreV1`, `CasesV1`, `JoinV1`, `ReportV1`, `CheckpointV1`) are preserved completely unchanged.

Recommended root serial check order (every declaration in every module has `#print axioms`; zero `sorry`/`admit`/new axioms; no `import ` lines in docstrings):
1. **`ZCodeTailKOneActiveDec4CoreV2.lean`** (14 theorems; imports accepted `Fresh.Cascade`, `Fresh.Localisation`, `ComparableTailFirstMovesV1`)
2. **`ZCodeTailKFSelectedGeneralDec4V1.lean`** (5 theorems; imports `CoreV2` + accepted `TailKFreshReaderRollingDec3V8`, `TailReturningBRollingDec3V4`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`)
3. **`ZCodeTailKOneActiveBeyondW1Dec4V1.lean`** (8 theorems; imports `CoreV2` only)
4. **`ZCodeTailKOneActiveDec4CasesV2.lean`** (6 theorems; imports `CoreV2` + accepted `TailKFreshReaderRollingDec3V8`, `TailReturningBRollingDec3V4`, `TailThirdHandoverV2`)
5. **`ZCodeTailKOneActiveDec4JoinV2.lean`** (2 theorems; imports `CoreV2`, `CasesV2` + accepted `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`)

**Explicit remaining complements (do not overclaim):**
- Root serial Lean verification and independent math/FRAME review are owed for all five new Lean files.
- After `GenuineOutsiderAt` / `GenuineOutsiderAtAny`: subsequent interaction of the newly forced outsider `u ∉ {1, b, c, f, x}` (and the remaining 6th/7th disparity readers) remains open (H1/Claude own active/fresh `y` interactions on their branches).
- After `AnchorReturnAt` (`IsMove ds Q (9/8)` in A1/A2/A3): actual continuation from `9/8` (where `¬InWay 1 (9/8)`, and under `¬SavedBandClearPoint` the second window `[9/8, 15/8]` is also clear-excluded) remains explicitly unresolved.
- `q ≠ b` at `J`, `b` clear at `J`, earlier prefix alternatives, physical arrangement/`d_min`/image/rescale bridge, and global `n = 8` assembly remain open.
