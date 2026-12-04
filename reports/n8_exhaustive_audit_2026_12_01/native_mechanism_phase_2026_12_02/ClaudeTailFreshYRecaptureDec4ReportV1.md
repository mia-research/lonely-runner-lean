# ClaudeTailFreshYRecaptureDec4: c recaptured and selected at P (ReportV1)

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-FRESH-Y-RECAPTURE (Actual Remaining Work item 1).

Grade: **DRAFT**. This is report-only. Nothing here is compiled, and no compilation credit is claimed. Root is the sole serial compiler. Result: **partial**. One nontrivial native recapture branch, c selected at P, is carried through two actual moves. The remainder is listed in §6.

## 0. Drift gate

1. **Item:** Actual Remaining Work v4, item 1, the outsider/recapture continuation of the derived tail states.
2. **State:**
   - the accepted CoreV2 word: K →f L →c M →b N, with M = nextOpening c L and N = nextOpening b M;
   - y in way at N, and P = nextOpening y N (the LOW face's actual selection at N);
   - c in way at P and actually selected, with R = nextOpening c P.
3. **What is derived:**
   - c's recapture data;
   - the clearances at R;
   - the actual selector class at R;
   - the b-selected continuation R → Q.
4. **Reused:** the paid returned-second law at K (`returned_second_excludes_first`, used for 3f < c only, not at N or P); `actual_HJK_endpoint_bound`; the JoinV2 prefix producers and `actual_H_window`; `tail_state_excludes_lonely`. The private paid `recapture_past_exit` and `captured_max` (TailThirdHandoverV2) are restated locally, because private declarations cannot be imported.
5. **Remaining:** §6.

## 1. Generic laws (the composable core)

**`retained_under_max`.** Suppose the actual move at T selects q, so U = nextOpening q T. Then every s ∈ ds in way at T with s < 3q is clear at U.

*Proof.*
- s's opening is at most U (the actual maximum).
- From s's own phase k + 1/8 at that opening, s travels s(U − O_s) < s(U − T) < 3·q(U − T) < 3/4.
- If O_s = U, s is at its own opening.

This generalises the retention half of the paid returned-second law. It is a law about the maximum, not a margin.

**`selected_step_dichotomy`.** After an actual selected step, either U is lonely, or the actual selector r at U satisfies r ≠ q and (r in way at T ⇒ 3q ≤ r). So the next selector is either a **fresh entrant** (clear at T, entering during the step) or an active reader **at least three times faster**.

**`fresh_entry_strip`.** Suppose a reader is clear at T and in way at U, with s(U − T) < g. Then k − 1/8 − g < s·T ≤ k − 1/8, and its next opening has phase k + 1/8.

## 2. c recaptured at P and actually selected (`c_recapture_selected_step`)

All of the following is derived from the actual history. Nothing is supplied as a margin.

**Recapture data:**
- 3/4 < c(P − M), from c's own phase n_c + 1/8 at M and its re-entry at P.
- c's window label m_c at P satisfies **n_c + 1 ≤ m_c**: c has completed at least one lap since M (`label_advance`, exact integer labels).
- **8y < 3c is derived, not assumed.** c(N − M) < 1/12 forces c(P − N) > 2/3, while c(P − N) < (c/y)·(1/4).

**Time and position bounds** (local, for the named handover only):
- y ≥ 1 gives P − N < 1/4;
- c > 45/7 gives R − P < 7/180;
- 1/8 < P;
- R < 1421/1710 + 1/4 + 7/180, which is less than 9/8. A coarse bound crossing 7/8 is not treated as a gap.

**At R:**

| reader | outcome | reason |
|---|---|---|
| c | clear | own opening; c·R = m_c + 1/8 |
| y | clear, y(R − P) < 3/32 | own phase n + 1/8 at P; y < 3c/8 |
| f, x active at P | clear | `retained_under_max`: f < 3c, and x < 7c/45 < 3c |
| f, x clear at P | in way at R only from the strip | f: (k − 1/8 − 1/12, k − 1/8]; x: (k − 1/8 − 7/180, k − 1/8] |
| anchor 1 at P | **clear whenever 1 ∈ ds** | if it were in way at P, retention would clear it at R, yet R ∈ (7/8, 9/8) puts it in way (exact window) |
| anchor 1 at R | in way only if P ≤ 7/8 < R | fresh entry across 7/8 |
| b | explicit | b > 3c, so it is neither retained nor excluded |

**Selector at R:** R is lonely, or the actual selector r ∉ {c, y} satisfies (r in way at P ⇒ 3c ≤ r).

**Join:** `actual_prefix_c_recapture_join` builds this from the raw B…J prefix under the chosen `NoFirstClear`. It removes a lonely R only strictly inside (1/8, 7/8). A lonely R at or after 7/8 is kept as a valid witness: isolation at any positive time suffices.

## 3. b selected at R (`c_then_b_step`)

Take Q = nextOpening b R. Then:
- Q − R < 1/76.
- c is clear at Q: c(Q − R) < 1/12 from its own phase at R.
- y is clear at Q: 3/32 + 1/12 of travel from its own phase at P, using y < b/8.
- b is clear at Q (its own opening).
- The dichotomy continues: Q is lonely, or its selector r ∉ {b, c, y} satisfies (r in way at R ⇒ 3b ≤ r).

The two results compose through the exported R-data: c·R = m_c + 1/8, y(R − P) < 3/32, and 8y < 3c.

## 4. What the actual history does NOT force (checked, not assumed)

The thresholds from LOW §4 (b ⇒ 3y < b, c ⇒ 8y < 3c, f ⇒ 53y < 21f, x ⇒ 77y < 45x) are necessary conditions only. Here 8y < 3c is a consequence of c's actual recapture, and it is never used as a sufficient test.

The actual maximum at N gives no old-reader constraint. At N the readers b, c, f, x and 1 are all clear (CoreV2), so only y and outsiders enter that maximum. **No proposed sub-face was shown unreachable.** In particular, nothing in the history excludes c being in way at P.

## 5. Mechanism classification (rule 22)

| item | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| c recaptured at P | n_c + 1 ≤ m_c; 3/4 < c(P − M); 8y < 3c | y's step is long relative to c's lap: 1/6 < y(P − N) < 1/4 | old fast reader laps during a slow reader's step. **Different** from the high/mid facets; it is the recapture law, the same as the paid returned-second capture data, at a new place |
| c selected at P | c's opening is the actual maximum at P | IsMove at P | standard selected step; retention by `retained_under_max` (**same** as the returned-second retention, generalised) |
| y retained at R | y(R − P) < 3/32 | y < 3c/8, derived from recapture | **same** retention law |
| anchor clear at P | 1 ∈ ds | the c maximum plus R < 9/8 | **same** law, with the exact anchor window |

## 6. Unresolved complement (explicit)

1. **b at R.** b > 3c, so b is neither retained nor excluded. If b was clear at P, its travel b(R − P) < b/(4c) has no bound below 3/4. Branch b selected at R is continued (§3); b in way but not selected falls under the selector clause.
2. **Fresh entrants f, x at R.** These are possible only from the exact strips. Whether the history's phase f·P = n_f + 1/8 + f(P − L) can lie in the strip is not decided here. **Not understood.**
3. **An outsider r at R** with r clear at P, or with 3c ≤ r: the new-reader continuation, as in every branch.
4. **At P: a selector other than c.** This includes b selected at P (LOW face §5 covers b-selected only on c ≤ y), f or x recaptured and selected, the anchor, and outsiders. Only c-selected is done here. **Open.**
5. **The anchor continuation beyond 7/8.** This is ZCode's neighbouring A1/A2/A3 route and is deliberately not duplicated.
6. **Reachability:** not proved, and not required for conditional coverage.

## 7. Physical application

The normalised readings here may tie. Applying the result to a physical arrangement consumes the retained data: arrangement (positive distinct speeds), d_min, normalised-image equality and time rescale, exactly as in the paid Root1 physical consumer. No universal membership of this branch is claimed.

## 8. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailFreshYRecaptureDec4CoreV1.lean` | `TailKFreshReaderRollingDec3V8` | private helpers: `opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`, `gap_time`, `clear_after_phase`, `recapture_window`, `threshold_reader`, `label_advance`, `one_clear_le`, `one_inWay_of_window`, `step_or_lonely`, `captured_max`, `chain_bounds`. Public: `retained_under_max`, `selected_step_dichotomy`, `fresh_entry_strip`, `c_recapture_selected_step`, `c_then_b_step` |
| `ClaudeTailFreshYRecaptureDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_prefix_c_recapture_join` |

The theorems do not use "y clear at M" or 3y ≤ b, so they apply on the LOW face (and wherever c is recaptured at P). That overlap with H1's active-y slice is recorded and not claimed.

Engineering:
- `linarith only` with small helpers;
- `field_simp` only in the phase helpers;
- `omega` and `exact_mod_cast` only in `label_advance`;
- no comment line starts with `import`;
- heartbeats left at 800000.

## 9. Frame

Every instant is an actual selected opening or a recorded lonely instant. Maxima are over active readers only, with ties kept, and the anchor is included through its actual phase. The local travel bounds belong to named handovers.

There is no cap, window floor, clock, time or move budget, density, coverage template or counting tool. No runner is stationary.

## 10. Owed

- Root serial compile: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Independent maths and frame review.
