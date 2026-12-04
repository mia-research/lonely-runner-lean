# ClaudeTailFreshYDec4 — a fresh outsider y selected at N (ReportV1)

Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-FRESH-Y-HIGH (Actual Remaining Work item 1).

Grade: **DRAFT [PROVISIONAL — rules-auditor unavailable]**. Report-only; nothing here is compiled; root is the sole serial compiler. The rules-auditor gate could not run (this worker has Read/Write/Glob/Grep only, no agent tool), so it is owed (attempted 2026-12-04). Self-audit: §6. No grade moves until the compile and the gate clear.

## 1. The word

This is the accepted CoreV2 branch (`ClaudeTailKFReturnDec4CoreV2`, third alternative, b sub-branch):

1. K = nextOpening b J; c and f are both in way at K, and the actual maximum selects f.
2. L = nextOpening f K, with c in way at L.
3. M = nextOpening c L. This is c's own opening; the selection L → M by c is what CoreV2 records.
4. b is in way at M, and N = nextOpening b M. This is b's own opening.
5. y is in way at N, the actual move at N selects y, and P = nextOpening y N.
6. **Fresh**: y is clear at M. H1 owns the case where y is active at both M and N.

Nothing about a recovery profile is assumed. All applicability is derived from the raw prefix and the named openings.

## 2. Local bounds, derived (not premises)

These come from the paid prefix producers: 7f < 3c (`actual_event_ratios`), 3x < b (`actual_bcf_history_b_return_forces_late_x`), 15x < 7f (`actual_history_fresh_returns_separate_from_x`) and 1/8 < H < 91/228 (`actual_H_window`). From them:
- x ≥ 1 gives f > 15/7.
- The paid returned-second law at K, where c and f are both active, gives 3f < c, so c > 45/7 > 19/3.

| step | own-opening product | time bound | source |
|---|---|---|---|
| J → K (b) | b(K−J) < 1/4 | K < 2869/4332 = 151/228 | `actual_HJK_endpoint_bound` |
| K → L (f) | f(L−K) < 1/4 | L − K < 7/60 | f > 15/7 |
| L → M (c) | c(M−L) < 1/4 | M − L < 7/180 (< 3/76) | c > 45/7 |
| M → N (b) | b(N−M) < 1/4 | N − M < 1/76 | b > 19 |
| N → P (y) | y(P−N) < 1/4 | P − N < 3/76 if b < 3y; < 1/76 if y ≥ b | y > 19/3, resp. y > 19 |

- N < 151/228 + 7/60 + 7/180 + 1/76 ≈ 0.83100.
- In the b < 3y facet, P < N + 3/76 ≈ 0.87047 < 7/8.
- If y ≥ b, P < N + 1/76 ≈ 0.84416. This is the brief's figure (it used 3/76 for M − L, giving N < 79/95 and P < 321/380).

These are local bounds for the named moves only. None of them is a budget or a global premise.

## 3. Classification

The brief's split is y ≥ b versus y < b. The mechanism actually splits at **b < 3y versus 3y ≤ b**, and y ≥ b lies inside the first part:

| face | contains | status |
|---|---|---|
| **high facet: b < 3y** | y ≥ b, and also b/3 < y < b | `fresh_y_three_facet`, with `fresh_y_ge_b_facet` as the corollary |
| **low face: 3y ≤ b** | | entry feature only (`fresh_low_entry`); not resolved |

The high facet does not use "y clear at M". It also applies, unchanged, to an active-at-M y that is selected at N. That observation is recorded here and is not a claim on H1's task.

### 3.1 High facet, the derivation

Old-reader clearance at P uses each reader's own-opening phase from the actual history, plus local travel. The reader travel over N → P is ratio-bounded against the timing reader y, using y(P−N) < 1/4.

| reader | phase origin | travel to P | total |
|---|---|---|---|
| b | b·N = n_b + 1/8 (own opening) | b < 3y: < 3/4 | < 3/4, clear |
| c | c·M = n_c + 1/8 (own opening) | c(N−M) < 1/12 (vs b); c < y: < 1/4 | < 1/3 |
| f | f·L = n_f + 1/8 (own opening at K → L) | f(N−L) < 1/12 + 1/28; f < (3/7)y: < 3/28 | < 1/12 + 1/7 |
| x | x·J = n_x + 1/8 (own opening at H → J) | x(N−J) < 43/180 + 1/12; x < y: < 1/4 | < 0.573 |
| y | own opening at P | 0 | clear |
| 1 | 1/8 < P < 7/8 | | clear |

- Each total is below 3/4 after a phase of exactly n + 1/8, so `clear_of_window` gives clearance.
- **Conclusion (core):** P is lonely, or the actual move at P selects r ∉ {1, b, c, f, x, y}. The lonely alternative stays explicit.
- **Join:** the chosen tail state `NoFirstClear` removes the lonely alternative through JoinV2's `tail_state_excludes_lonely`, because P lies in (1/8, 7/8). The result is an actual seventh named selector.
- **Ties:** the move at N is the weak maximum over active readers, used only as `IsMove ds N (nextOpening y N)`. The move at P comes from `isMove_step`, a maximiser over active readers with ties kept.

### 3.2 Low face 3y ≤ b (rule 22)

**(i) Feature.** Proved by `fresh_low_entry`.
- The face satisfies y(N−M) < 1/12 by ratio with b.
- With k the window integer of y at N: k − 1/8 − 1/12 < y·M ≤ k − 1/8. So y entered its window from the clear side during (M, N), within 1/12 of travel.
- y's opening P has phase k + 1/8.
- The only bound on the step is y(P−N) < 1/4, so P − N < 1/(4y).

**(ii) What forces it.** Only the weak maximum at N: y's opening is at least every active reader's opening at N.
- b is clear at N by its own opening, so b's next window does not enter that maximum.
- The returned-second law **cannot** be used, because it requires both readers active at the source, and y was clear at M.
- No speed relation between y and the old readers follows from the history.

**(iii) Same or different mechanism: different.** The high facet clears the old readers by ratio against the timing reader. Here:
- b's travel b(P−N) < b/(4y) has no bound below 3/4 once 3y ≤ b, so b (and, for small enough y, c, f or x) can be back in way at P.
- P − N < 1/(4y) does not keep P below 7/8, so the anchor 1 and the `NoFirstClear` window are not guaranteed either.

The alternatives at P are:
- lonely (inside or outside (1/8, 7/8));
- an old reader recaptured (b, c, f, x, or 1 when P ≥ 7/8);
- an actual outsider.

Which of these occurs, and by what forcing, is **not understood**. It is the next step for this face, recorded as an explicit separate native face. No floor on y is introduced and the face is not excluded.

## 4. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailFreshYDec4CoreV1.lean` | `TailKFreshReaderRollingDec3V8` | 10 private helpers (`opening_gap`, `own_phase`, `ratio_travel`, `gap_time`, `clear_after_phase`, `one_clear`, `step_or_lonely`, `resolve_six`, `chain_bounds`, `entry_shape`); public `fresh_y_three_facet`, `fresh_y_ge_b_facet`, `fresh_low_entry` |
| `ClaudeTailFreshYDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_prefix_fresh_y_three_join` |

Engineering follows the CoreV2 pattern:
- small helpers and `linarith only`;
- explicit `A < B` endpoints before `mul_pos`/`sub_pos`;
- plain `field_simp` only in `opening_gap`, `own_phase` and `entry_shape`;
- heartbeats left at 800000.

`distInt_le` is written fully qualified (`Fresh.Cascade.distInt_le`), because both `Fresh.Cascade` and `Fresh.Localisation` export that name and both namespaces are opened.

The selection facts `IsMove ds L M` and `IsMove ds M N` are not premises. The facet's conclusion holds with only "b in way at M", so it applies to the CoreV2 branch, which supplies them, and to anything weaker.

## 5. Unresolved complement

- **Low face 3y ≤ b**: §3.2, not understood beyond the entry feature.
- The continuation after the seventh selector r at P.
- Outsider continuations at L and M in CoreV2.
- H1's faces (y active at M and N; c selected at K; c clear at L); ZCode (exactly one of c, f active at K); Band Parent2.
- Reachability of the branch is not proved.
- `NoFirstClear` is used only as the chosen conditional tail state in the join.
- Other admissible domains and the global physical n=8 result remain unproved. The physical connection remains eventual normalised cascade closure followed by the paid image/time transport.

## 6. Self-audit (provisional)

**Covered:**
- The arithmetic of every bound in §2 and §3.1 was rechecked by hand. The slimmest margin is P < 0.87047 against 7/8.
- Argument orders of the calls into V8, TailThirdHandover and JoinV2 were checked against their statements.

**Uncovered:**
- Compilation (owed to root).
- The rules-auditor frame check, especially on frame layers: whether the b < 3y split is reported in the owner's objects; scope wording in §3.
- An independent maths review of §3.2.

## 7. Frame

Every instant is an actual selected opening or a recorded lonely instant. Maxima are over active readers only, with ties kept. Clearances come from own-opening phases and named local travel.

There is no budget, clock, window floor, density, coverage template, counting tool, invented floor or profile guard. No runner is stationary: all readings are positive disparities ≥ 1, and normalised disparities may tie.
