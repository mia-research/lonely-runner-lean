# ClaudeTailFreshYLowDec4 — the low face 3y ≤ b (ReportV1)

Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-FRESH-Y-LOW (Actual Remaining Work item 1).

Grade: **DRAFT**. This is report-only and nothing here has been compiled. Root is the sole serial compiler. The independent review is root's.

**Result:** partial. The low face is **not closed**. §6 lists exactly what remains.

## 1. The word and the face

This is the accepted CoreV2 branch, the c-selected then b-selected sub-branch:
1. K = nextOpening b J. Both c and f are in way at K, and the actual maximum selects f.
2. L = nextOpening f K, and c is in way at L.
3. M = nextOpening c L, which is c's own opening.
4. b is in way at M, and N = nextOpening b M, which is b's own opening.
5. y is **clear at M** and in way at N. The actual weak maximum at N selects y, and P = nextOpening y N.
6. Low face: 3y ≤ b. This is the exact complement of the accepted high facet b < 3y.

H1 owns the case where y is active at both M and N; ZCode owns the generalised K consumer; Band owns Parent2.

## 2. Local quantities derived from the actual history (not premises)

**Prefix producers.** These are the same paid calls as JoinV2:
- `actual_event_ratios` gives 7f < 3c;
- `actual_bcf_history_b_return_forces_late_x` gives 3x < b;
- `actual_history_fresh_returns_separate_from_x` gives 15x < 7f;
- `actual_H_window` gives 1/8 < H < 91/228.

**Readers.** The returned-second law at K (c and f both active there) gives 3f < c. Hence f > 15/7 and c > 45/7.

**Named moves.** Each bound is checked as an exact fraction:
- K < 151/228;
- L − K < 7/60;
- M − L < 7/180;
- N − M < 1/76;
- so N < 1421/1710. This is `2869/4332+7/60+7/180+1/76` in the Lean, with 2869/4332 = 151/228.

**Old readers' own-opening phases and travel up to N:**

| reader | phase | travel up to N |
|---|---|---|
| x | x·J = n_x + 1/8 | x(N−J) < 43/180 + 1/12 |
| f | f·L = n_f + 1/8 | f(N−L) < 1/12 + 1/28 |
| c | c·M = n_c + 1/8 | c(N−M) < 1/12 |
| b | b·N = n_b + 1/8 | (own opening at N) |

## 3. The entry strip and the state at P (whole low face)

This is `fresh_low_P_state`.

**Entry.** Let n be y's window integer at N.
- y is clear at M, so y·M ≤ n − 1/8. This is `entry_shape`, proved from `Fresh.Cascade.distInt_le`.
- 3y ≤ b and b(N−M) < 1/4 give y(N−M) < 1/12.
- So n − 1/8 < y·N < n − 1/24.
- y·P = n + 1/8, and therefore 1/6 < y(P−N) < 1/4.

This confirms the brief's algebra exactly.

**Bounds that follow:**
- y ≥ 1 gives P − N < 1/4, so 1/8 < P < 1421/1710 + 1/4.
- 3y ≤ b gives b(P−N) > 1/2: since y's own opening at N, b has travelled more than half a lap.

**b's phase at P** is n_b + 1/8 + b(P−N). It is never assumed active or selected:
- **b clear at P**, or
- **b in way at P.** Then b(P−N) > 3/4. This is `recapture_window`, restated from the paid private `recapture_past_exit` pattern because private declarations cannot be imported. b has re-entered its next window, and its window integer exceeds n_b.

**The anchor 1** is in way at P only if 7/8 < P. When it is in way, it takes part in the active-reader comparison.

**At P:** y is clear (its own opening). P is lonely, or the actual step selects some r ≠ y. All active readers stay in the maximum, ties included.

## 4. Exact recapture thresholds (any y active at N)

This is `fresh_y_recapture_thresholds`, which uses only y's own opening gap y(P−N) < 1/4.

The test, for each old reader s with own phase at A and travel at most g₀ over (A, N]:
- recapture at P needs s(P−A) > 3/4;
- so s(P−N) > 3/4 − g₀;
- and since s(P−N) < (s/y)·(1/4), this forces s > ρy whenever ρ/4 + g₀ ≤ 3/4.

| reader | g₀ | ρ (exact, ρ/4 + g₀ = 3/4) | in way at P only if |
|---|---|---|---|
| b | 0 | 3 | 3y < b |
| c | 1/12 | 8/3 | 8y < 3c |
| f | 1/12 + 1/28 | 53/21 | 53y < 21f |
| x | 43/180 + 1/12 | 77/45 | 77y < 45x |
| 1 | P > 7/8, with N < 1421/1710 | | 301y < 1710 |

The anchor bound is exact: 1421/1710 + 301/6840 = 7/8.

**Consequence (`fresh_y_wide_P`).** If 3c ≤ 8y, then:
- c is clear at P;
- f is clear, since 21f < 7c ≤ (56/3)y < 53y;
- x is clear, since 45x < 21f < (56/3)y < 77y.

So P is lonely, or the actual step selects r ∉ {c, f, x, y}. Among the old readers only b (needing 3y < b) and the anchor (needing 301y < 1710) can then be in way at P.

## 5. Retention, and the mid sub-face c ≤ y

**y is kept clear when b is selected (`low_b_step_retains_y`).** If b is in way at P and actually selected, take Q = nextOpening b P:
- b(Q−P) < 1/4, and Q − P < 1/76;
- 3y ≤ b gives y(Q−P) < 1/12;
- from y's own phase n + 1/8 at P: n + 1/8 < y·Q < n + 5/24, so y is clear at Q;
- b is clear at Q (its own opening).

**General retention (`retained_by_selector`).** Any actual selector r at P with y < 3r keeps y clear at r's opening.

**Mid sub-face c ≤ y, 3y ≤ b (`fresh_low_mid_facet`).** Here y ≥ c > 45/7, so P − N < 7/180 and P < 595/684, and 595/684 < 7/8. The travel totals from each reader's own opening:

| reader | at P | at Q (b selected) |
|---|---|---|
| c (from M) | < 1/12 + 1/4 = 1/3 | < 1/3 + 1/12 |
| f (from L) | < 1/12 + 1/28 + 1/12 | < … + 1/36 |
| x (from J) | < 43/180 + 1/12 + 7/180 | < … + 1/12 |
| y | its own opening | < 1/12 after its own phase |
| 1 | clear, P < 595/684 | in the comparison when 7/8 < Q |

Every total is below 3/4.

**Outcome at P:**
- P is lonely;
- or an actual selector lies outside {1, b, c, f, x, y};
- or b is selected. Then 1/8 < Q < 151/171, the readers b, c, f, x, y are clear at Q, and Q is lonely or selects r ∉ {b, c, f, x, y}. The anchor can be that r only if 7/8 < Q. The bound Q < 151/171 comes from 595/684 + 1/76 = 151/171.

**Joins (`ClaudeTailFreshYLowDec4JoinV1`).** These take the raw B…J prefix. `NoFirstClear` is the chosen tail-state hypothesis.
- In the mid join, P < 7/8 removes lonely-at-P. Lonely-at-Q stays only with 7/8 ≤ Q, as a valid all-clear witness.
- In the state join, lonely-at-P stays only with 7/8 ≤ P.

## 6. What remains (rule 22)

| item | (i) feature | (ii) forcing | (iii) mechanism | status |
|---|---|---|---|---|
| b re-entry at P (whole face) | b(P−N) > 3/4, so b is in its next window | weak maximum at N excludes clear b; y's step exceeds 1/2 of b's lap | same capture/opening law; resolved when b is selected (y retained) | understood at P; Q resolved on the mid sub-face only |
| anchor at P or Q | 7/8 < P (needs 301y < 1710) or 7/8 < Q | P − N < 1/(4y); no time budget forces P < 7/8 | anchor enters the actual comparison | explicit alternative; continuation open |
| **slow sub-face 8y < 3c** | c, and possibly f (53y < 21f) or x (77y < 45x), can be recaptured during y's step | only the weak maximum at N; y is clear at M, so the returned-second law does not apply | **different**: an old fast reader laps during a slow reader's step | **not understood** beyond the thresholds; next step |
| 3c ≤ 8y < 8c (between wide and mid) | c, f, x clear at P (`fresh_y_wide_P`) | as above | at P the same; at a b-selected Q, c's total < 1/12 + 2/3 + 1/12 can exceed 3/4 | P understood; Q not resolved |
| selector at P an outsider, or b not selected | actual r ∉ named set | actual maximum | continuation of a new reader | open, as in every branch |

A branch nonemptiness witness is not used and not required.

## 7. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailFreshYLowDec4CoreV1.lean` | `TailKFreshReaderRollingDec3V8` | 13 private helpers (`opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`, `gap_time`, `clear_after_phase`, `recapture_window`, `threshold_reader`, `one_clear_le`, `step_or_lonely`, `entry_shape`, `chain_bounds`, `low_mid_Q`); 6 public theorems (`fresh_low_P_state`, `fresh_y_recapture_thresholds`, `fresh_y_wide_P`, `low_b_step_retains_y`, `retained_by_selector`, `fresh_low_mid_facet`) |
| `ClaudeTailFreshYLowDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_prefix_fresh_low_state_join`, `actual_prefix_fresh_low_mid_join` |

Engineering follows CoreV2:
- small helpers and `linarith only`;
- explicit `A < B` endpoints;
- plain `field_simp` only in `opening_gap`, `own_phase` and `entry_shape`;
- `Fresh.Cascade.distInt_le` written fully qualified;
- `not_le.mp` used rather than `lt_of_not_ge`;
- heartbeats left at 800000.

**Scope notes:**
- `fresh_y_recapture_thresholds` and `fresh_y_wide_P` do not use the low face, y's state at M, or the selection at N beyond what they state. They apply to any y in way at N.
- `fresh_low_mid_facet` does not use "y clear at M". These overlaps with H1's slice are recorded and not claimed.

## 8. Frame

Every instant is an actual selected opening or a recorded lonely instant. Maxima are over active readers only, with ties kept, and the anchor is included when its phase is in way.

Clearances come from own-opening phases and named local travel, with integer labels kept. There is no budget, clock, window floor, density, coverage template, counting tool, invented floor or profile margin. No runner is stationary: all disparities are ≥ 1, and normalised disparities may tie.

## 9. Owed

- Root serial compile: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Independent maths and frame review, especially §4 and the §6 classification.
