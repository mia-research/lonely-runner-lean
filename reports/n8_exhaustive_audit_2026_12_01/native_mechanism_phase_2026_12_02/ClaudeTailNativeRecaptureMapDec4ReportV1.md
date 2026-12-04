# ClaudeTailNativeRecaptureMapDec4: the native recapture map and the fresh-x entry at T (ReportV1)

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-NATIVE-RECAPTURE-MAP (Actual Remaining Work v4, item 1).

Grade: **DRAFT**. Report-only; not compiled; no credit claimed. Result: **partial**. One statement now covers three slow-entry steps. The x branch at T is derived when x is actually selected at T. The open complement is listed in §5.

## 0. Drift gate

1. **Item:** ARW v4 item 1. This continues FreshFAfterC §5.1: a reader clear at R or S that enters during the next fast step.
2. **Actual word:**

   K →f L →c M →b N →y P →c R →f S →c T →x V

   - x is clear at S, in way at T = nextOpening c S, and actually selected at T.
   - The selections L→M, M→N, N→P, P→R, R→S and S→T are **supplied branch moves**. The join carries them and returns them unchanged. The core does not use them: it uses only the opening identities R = nextOpening c P, S = nextOpening f R and T = nextOpening c S.
   - T→V is the actual move that the core uses.
3. **Reused, not re-proved.** From the checked `ClaudeTailFreshYRecaptureDec4CoreV2`:
   - `fresh_entry_strip`
   - `selected_step_dichotomy`

   Also reused:
   - the paid returned-second law at K (3f < c);
   - `actual_HJK_endpoint_bound`;
   - the JoinV2 prefix producers;
   - `tail_state_excludes_lonely`.

   No new general law is proposed. `slow_entry_after_fast_step` composes the two CoreV2 laws with own-phase arithmetic.
4. **Not duplicated:**
   - the high-y clear case (paid);
   - H1's c-selected K fresh y;
   - Band root 50;
   - ZCode A1/A2/A3.

## 1. The map (y,b,N,P) ↦ (f,c,R,S) ↦ (c,x,S,T,V)

`slow_entry_after_fast_step` takes the following inputs:
- a fast reader q in way at T, with U = nextOpening q T;
- a slow reader s with 3s ≤ q, clear at T and in way at U;
- the actual move U → V = nextOpening s U.

It does **not** take q's selection at T: the strip depends only on U being q's own opening.

**Exact output (integers m_q and k):**

| quantity | value |
|---|---|
| q's phase at U | q·U = m_q + 1/8 |
| s's phase at V | s·V = k + 1/8 |
| order | T < U < V |
| s's travel T→U | s(U − T) < 1/12 |
| s at T | k − 1/8 − 1/12 < s·T ≤ k − 1/8 |
| s at U | k − 1/8 < s·U < k − 1/24 |
| s's travel U→V | 1/6 < s(V − U) < 1/4 |
| q's travel U→V | 1/2 < q(V − U); recaptured at V only if q(V − U) > 3/4 |
| clear at V | s and q is clear at U |
| selector at V | lonely, or r ≠ s with (r in way at U ⇒ 3s ≤ r) |

**Instances:**

| instance | (q, s, T, U, V) | ratio premise and its source | label | extra derived comparison |
|---|---|---|---|---|
| LOW y at N | (b, y, M, N, P) | 3y ≤ b (face choice) | first entry at its label | none |
| fresh f at R | (c, f, P, R, S) | 3f < c (paid returned-second at K) | n_f + 1 ≤ k_f | 46y < 21f (FreshFAfterC §1) |
| fresh x at T | (c, x, S, T, V) | 3x ≤ c (from 15x < 7f and 3f < c) | n_x + 1 ≤ k | 14y < 15x (§2 below) |

**What transfers without change:**
- the strip arithmetic;
- the slow-step travel window (1/6, 1/4);
- the fast reader's travel > 1/2 and its recapture threshold 3/4;
- the selector dichotomy.

**What changes per instance:**
- the ratio premise and its source;
- the label (first entry, or advance by at least one);
- the comparison with y that the label advance forces;
- which readers carry own phases into the step.

**`retained_through_step`** is the retention half of the map. Take a reader s with own phase at A and cumulative travel g ≥ s(V − A), with s ≤ ρq, and a fast reader q in way at V with W = nextOpening q V. Then s is clear at W whenever g + ρ/4 ≤ 3/4. It compresses `low_b_step_retains_y`, `c_then_b_step` and `fresh_f_then_c_step`, each of which is an instance with its own named g and ρ.

## 2. The x branch: x clear at S, in way at T (`fresh_x_entry_at_T`, `fresh_x_selected_at_T`)

**History used:**
- x's own phase x·J = n_x + 1/8;
- x(N − J) < 43/180 + 1/12, from `chain_bounds`;
- y's own phase y·P = n_y + 1/8;
- the actual openings P→R (c), R→S (f) and S→T (c).

**Travel of x by segment:**

| segment | bound | reason |
|---|---|---|
| P→R | x(R − P) < 7/180 | x < 7c/45 |
| R→S | x(S − R) < 7/60 | x < 7f/15 |
| S→T | x(T − S) < 7/180 | x < 7c/45 |

**Strip.** From `fresh_entry_strip` with gap 7/180:
- k − 1/8 − 7/180 < x·S ≤ k − 1/8;
- k − 1/8 < x·T < k − 31/360;
- x·nextOpening x T = k + 1/8.

**Label advance.** x·S > x·J = n_x + 1/8, so k > n_x, and therefore **n_x + 1 ≤ k**. Hence **3/4 < x(T − J)**: this is a recapture of x, not a first passage.

**Derived comparison: 14y < 15x.** Suppose instead that 15x ≤ 14y. Then x(P − N) < (14/15)(1/4) = 7/30, and the total travel is bounded by

x(T − J) < 43/180 + 1/12 + 7/30 + 7/180 + 7/60 + 7/180 = 3/4.

This contradicts 3/4 < x(T − J).

**Consequences for y:**
- y < c/6 and y < f/2;
- y(T − P) < 1/24 + 1/8 + 1/24 = 5/24;
- so **y is clear at T**.

**x actually selected at T** (the third instance, q = c and s = x):
- x·V = k + 1/8;
- 19/90 < x(V − T) < 1/4; the lower bound 19/90 uses x·T < k − 31/360 and is sharper than the generic 1/6;
- c·T = m_c + 1/8 and 1/2 < c(V − T); c is recaptured at V only after travel > 3/4;
- y(V − P) < 5/24 + 15/56 = 10/21, so y is clear at V. This is `retained_through_step` with g = 5/24 and ρ = 15/14;
- x is clear at V;
- **selector at V:** V is lonely, or the actual selector r satisfies r ∉ {x, y} and (r in way at T ⇒ 3x ≤ r);
- every active reader and every tie stays in the maximum;
- in the join, a lonely V is kept as a witness when 7/8 ≤ V, since loneliness at any positive time counts. `NoFirstClear` removes it only strictly inside (1/8, 7/8).

**Strip occupancy.** The history does not decide whether x·S can lie in its strip. The constraints above are recorded, and the result is coverage conditional on them. No feasibility is claimed and no witness is supplied.

## 3. Rule 22: same or different mechanism

| item | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| y at N (LOW) | strip < 1/12 under b's opening | 3y ≤ b | map instance 1 |
| f at R | strip < 1/12 under c's opening; n_f + 1 ≤ k_f | 3f < c; f laps during y's step | map instance 2 |
| x at T | strip < 7/180 under c's opening; n_x + 1 ≤ k | 3x ≤ c, from 15x < 7f < 7c/3; x(T − J) > 3/4 forces 14y < 15x | map instance 3; same as instance 2 plus a sharper gap |
| y retained at V | y(V − P) < 10/21 | 14y < 15x and the own phase at P | `retained_through_step` |

All three entries are one mechanism after relabelling. No bespoke case was created.

## 4. Composable application

`actual_word_fresh_x_join` takes the raw B…J prefix with `NoFirstClear`. It returns:
- 7f < 3c, 3x < b and 15x < 7f;
- the six supplied moves, unchanged;
- all §2 data, including 1/8 < V;
- the selector clause at V, with a lonely V kept only when 7/8 ≤ V.

## 5. Explicit complement (not covered here)

1. **f at V.** f > 15x/7 and f's phase is k_f + 1/8 at S. f may be recaptured during S→T→V, and its state at V is left explicit.
2. **c recaptured at V but not selected; b at V; outsiders at V; readers clear at T that enter during x's step.** These fall under the selector clause and are not classified.
3. **The anchor.** If 1 ∈ ds and the anchor is in way at T, `retained_under_max` applies with q = x, because 1 ≤ x < 3x. This is not exported here. The anchor's continuation beyond 7/8 is ZCode's route. A bound that crosses 7/8 is not a new gap.
4. **x clear at S and in way at T but not selected at T.** Only the entry data of `fresh_x_entry_at_T` hold; the step from T is the other selector's.
5. **Other selectors at P, R or S.** The supplied moves fix the branch.
6. **Strip occupancy for x·S.** Undecided. NOT EXCLUDED is not feasibility.
7. **Supplied moves.** L→M through S→T must be provided by an actual-word consumer.

## 6. Physical application

Per-subject use consumes the retained positive distinct arrangement, d_min, normalised-image equality and time rescale, as in the paid Root1 consumer. Normalised disparities may tie. No runner is stationary, and no universal membership is claimed.

## 7. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailNativeRecaptureMapDec4CoreV1.lean` | `ClaudeTailFreshYRecaptureDec4CoreV2` | private helpers: `opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`, `gap_time`, `clear_after_phase`, `recapture_window`, `int_step`, `chain_bounds`. Public: `slow_entry_after_fast_step`, `retained_through_step`, `fresh_x_entry_at_T`, `fresh_x_selected_at_T`, `actual_word_fresh_x` |
| `ClaudeTailNativeRecaptureMapDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_word_fresh_x_join` |

Engineering:
- the root fixes are applied: integer statements are spaced, and `hf` is in `chain_bounds`'s f < b/7 step;
- `linarith only` throughout;
- no `sorry` or `admit`, and no new axioms;
- no comment line starts with `import`.

There is no imported recurrence, budget, time cap, floor or literature template.

SHA-256 hashes are owed to root; this tool set cannot compute them.

## 8. Owed

- Root serial compile: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Independent maths and frame review.
