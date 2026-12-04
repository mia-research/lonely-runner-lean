# ClaudeTailFreshFAfterCDec4: fresh f after the actual c recapture (ReportV1)

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-FRESH-F-AFTER-C-RECAPTURE (Actual Remaining Work item 1).

Grade: **DRAFT**. Report-only; not compiled; no credit claimed. Result: **partial**. The fresh-f strip is classified, the f step and a following c step are derived, and the open complement is listed in §5.

## 0. Drift gate

1. **Item:** Actual Remaining Work v4, item 1. This continues the NOT UNDERSTOOD fresh-f entry recorded in RecaptureV1 §6.2.
2. **Actual word:**

   K →f L →c M →b N →y P →c R →f S

   - f is clear at P, in way at R, and actually selected at R.
   - The selections L → M, M → N and N → P are **supplied branch moves**. The join carries them as hypotheses and returns them unchanged. They are not derived, and the core does not use them.
   - P → R (c) and R → S (f) are actual moves that the core uses.
3. **What is derived:**
   - f's label advance;
   - f's exact entry strip;
   - the speed relation 46y < 21f;
   - the f step to S, with clearance of f and y and retention of the active x and anchor;
   - the class of the actual selector at S;
   - the c-selected continuation S → T.
4. **Reused, not re-proved:**
   - from `ClaudeTailFreshYRecaptureDec4CoreV2`, which root is still checking: `c_recapture_selected_step` (the R data), `retained_under_max`, `selected_step_dichotomy` and `fresh_entry_strip`;
   - the paid returned-second law at K (3f < c) and `actual_HJK_endpoint_bound`;
   - the JoinV2 prefix producers and `tail_state_excludes_lonely`.
5. **Remaining:** see §5.

The CoreV2 dependency is a risk: if CoreV2 fails its check, this module fails with it.

## 1. Does the history forbid the fresh-f strip?

**No.** Below is everything the history forces when f is clear at P and in way at R. None of it is a contradiction, so the strip is a genuine branch. Reachability is not proved, and that is not required for conditional coverage.

**Own phases used:**

| reader | phase | instant |
|---|---|---|
| f | n_f + 1/8 | L |
| c | n_c + 1/8 | M |
| c | m_c + 1/8, with n_c + 1 ≤ m_c | R |
| y | n_y + 1/8 | P |

**Label advance.**
- f is in way at R with window label k_f. The strip gives f·P ≤ k_f − 1/8, while f·P > n_f + 1/8.
- So k_f > n_f + 1/4, and therefore **n_f + 1 ≤ k_f** (integer step).
- Hence **3/4 < f(R − L)**: f has re-entered a later window. This is a recapture of f, not a first passage.

**The speed relation forced by f's recapture: 46y < 21f.**
- f(R − L) = f(N − L) + f(P − N) + f(R − P).
- The pieces are bounded by f(N − L) < 1/12 + 1/28 and f(R − P) < 1/12 (since f < c/3).
- So f(P − N) > 23/42, while f(P − N) < (f/y)·(1/4).

This is the same derivation as 8y < 3c for c, applied to the reader f. It is derived, not assumed.

**Entry strip** (from `fresh_entry_strip`, with f(R − P) < 1/12):
- k_f − 1/8 − 1/12 < f·P ≤ k_f − 1/8;
- k_f − 1/8 < f·R < k_f − 1/24;
- hence f·S = k_f + 1/8 and **1/6 < f(S − R) < 1/4**. Also S − R < 7/60, since f > 15/7.

## 2. The f step R → S and the state at S (`fresh_f_after_c_recapture`)

| reader | at S | reason |
|---|---|---|
| f | clear | own opening |
| y | clear | own phase at P; y(S − P) < 3/32 + 21/184, with y < (21/46)f |
| x active at R | clear | `retained_under_max` (x < 7f/15 < 3f) |
| anchor active at R (if 1 ∈ ds) | clear | `retained_under_max` (1 < 3f) |
| c | **explicit** | phase m_c + 1/8 at R; 1/2 < c(S − R), because c > 3f; in way at S only if c(S − R) > 3/4 |
| b, outsiders, readers clear at R | explicit | selector clause |

**Selector at S.** S is lonely, or the actual selector r ∉ {f, y} satisfies (r in way at R ⇒ 3f ≤ r). Every active reader and every tie stays in the maximum. In the actual-word join, `NoFirstClear` removes a lonely S only strictly inside (1/8, 7/8). A lonely S at or after 7/8 remains as a valid witness.

**c selected at S (`fresh_f_then_c_step`).** Take T = nextOpening c S. Then:
- T − S < 7/180;
- c is clear (its own opening);
- f is clear: f(T − S) < 1/12 from its own phase at S;
- y is clear: its cumulative travel from P is below 3/32 + 21/184 + 3/32;
- the selector rule continues at T: r ∉ {c, f, y}, with (r in way at S ⇒ 3c ≤ r).

## 3. Same or different mechanism (rule 22)

**Same mechanism, relabelled.** The fresh-f step at R is the native slow-reader/fast-recapture step that the LOW face found for y at N.

| element | LOW: y at N | here: f at R |
|---|---|---|
| fast reader making the previous step | b, own opening at N | c, own opening at R |
| ratio that makes the entry strip thin | 3y ≤ b, so strip < 1/12 | 3f < c, so strip < 1/12 |
| entry strip | n − 1/8 < yN < n − 1/24 | k_f − 1/8 < fR < k_f − 1/24 |
| slow step travel | 1/6 < y(P − N) < 1/4 | 1/6 < f(S − R) < 1/4 |
| fast reader travel during the slow step | b(P − N) > 1/2 | c(S − R) > 1/2 |
| fast reader recaptured | only after travel > 3/4 | only after travel > 3/4 |

The only change is the labels:
- (y, b, N, P) ↦ (f, c, R, S);
- the label advance n_f + 1 ≤ k_f, which was not present for y at N, because there y's entry was its first at that label.

The c-selected continuation at S is the same retention law as `low_b_step_retains_y`, with c in b's role. No foreign recurrence and no budget is involved: each step uses its own named local bound.

## 4. Feature / forcing table

| item | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| fresh f at R | n_f + 1 ≤ k_f; strip of width < 1/12 below k_f − 1/8; 46y < 21f | f laps during y's step (f(P − N) > 23/42) and enters during c's short step | same as y at N (§3) |
| f selected at R | actual maximum at R | IsMove at R | standard selected step |
| c at S | c(S − R) > 1/2 from phase m_c + 1/8 | c > 3f (paid returned-second at K) | same as b at P (LOW) |

## 5. Unresolved complement

1. **c recaptured at S but not selected; b at S; outsiders at S; readers clear at R that enter during f's step.** For x clear at R, entry travel is x(S − R) < 7/60. For the anchor clear at R, entry is only if R ≤ 7/8 < S. These belong to the native next-reader interaction, at the selector clause.
2. **Beyond T.** The cumulative travel of y and f from their own phases grows step by step. Each further step needs its own named bound; none is assumed.
3. **Exact strip occupancy.** Whether f·P can lie in its strip is not decided. The history gives only the constraints of §1, which do not exclude it.
4. **Other selectors at P or R.** These are open; see RecaptureV1 §6.
5. **The anchor continuation beyond 7/8.** This is ZCode's A1/A2/A3 route and is not duplicated here.
6. **Supplied moves.** L → M, M → N and N → P remain supplied branch selections, so an actual-word consumer must provide them.

## 6. Physical application

Applying this to a physical arrangement consumes the retained positive distinct arrangement, d_min, normalised-image equality and time rescale, as in the paid Root1 consumer. Normalised readings may tie. No runner is stationary, and no universal membership is claimed.

## 7. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailFreshFAfterCDec4CoreV1.lean` | `ClaudeTailFreshYRecaptureDec4CoreV2` | private helpers: `opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`, `gap_time`, `clear_after_phase`, `recapture_window`, `int_step`, `chain_bounds`. Public: `fresh_f_after_c_recapture`, `fresh_f_then_c_step` |
| `ClaudeTailFreshFAfterCDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_word_fresh_f_after_c_join` |

Engineering:
- the root fixes are applied: integer statements are spaced (`a < b`, `a + 1 ≤ b`), and `hf` is included where f < b/7 is weakened from 9f < b;
- `linarith only` with small helpers throughout;
- no comment line starts with `import`.

SHA-256 hashes are owed to root; this tool set cannot compute them.

## 8. Owed

- Root serial compile, after CoreV2 is accepted: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Independent maths and frame review.
