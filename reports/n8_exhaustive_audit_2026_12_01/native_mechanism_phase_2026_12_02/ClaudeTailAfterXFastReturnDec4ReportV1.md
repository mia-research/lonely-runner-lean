# ClaudeTailAfterXFastReturnDec4: f after the fresh-x step, and the actual b/c continuations (ReportV1)

Rules: 1, 5, 6, 7, 8, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-AFTER-X-FAST-RETURN (Actual Remaining Work v4, item 1; G1 with its G2 classification).

Grade: **DRAFT**. Report-only; not compiled; no credit claimed. Result: **partial**. f's state at T is settled, and the f-in-way-at-V branch is classified. In that branch, every continuation through actual b/c selections at W is derived up to a terminal alternative. The complement is listed in §6.

## 0. Drift gate

1. **Item:** ARW v4 item 1. This continues NativeMap §5.1 (f's state at V).
2. **Actual word:**

   K →f L →c M →b N →y P →c R →f S →c T →x V →f W

   - Every transition is an explicit `IsMove` input, returned unchanged: K→L through V→W in both the core and the join.
   - No selection is inferred from an opening identity.
   - **f in way at V is the branch premise.** It is kept conditional: its consequences (label advance, 8x < 3f) are derived, not its occurrence.
3. **Derived:**
   - f clear at T;
   - f's recapture data at V;
   - retention of x and y through V→W;
   - the selector class at W;
   - the actual continuations W →c Z →b Q, W →b Z →c Q, and b's return Q →b Q'.
4. **Reused, not re-proved:**
   - from the checked RecaptureCoreV2: `retained_under_max` and `selected_step_dichotomy`;
   - from NativeMapCoreV1 (frozen, checks queued; a dependency risk): `actual_word_fresh_x` and `slow_entry_after_fast_step`;
   - the paid returned-second law, 3f < c;
   - the JoinV2 prefix producers and `tail_state_excludes_lonely`.
5. **Not duplicated:**
   - H1 premise discharge;
   - H1 c-selected K fresh y;
   - Band root 50;
   - ZCode's anchor return after 9/8.

## 1. Source distinction: f is clear at T (`f_clear_at_T`)

f's own phase is f·S = k_f + 1/8, because S = nextOpening f R. With 3f < c, the step S→T gives f(T − S) < (1/3)·c(T − S) < 1/12. So f·T lies in (k_f + 1/8, k_f + 5/24), and **f is clear at T**.

This settles the brief's question. The paid return law for a reader already active at T (giving 3x < f) has **no instance** in this word. The active-at-T branch is excluded by f's own phase, not assumed away. Only the clear-at-T law is used.

## 2. f in way at V: the native recapture (`old_reader_return_in_slow_step`)

Instance (s, q, A, B, C) = (f, x, S, T, V), using f's own phase at S, f(T − S) < 1/12 and x(V − T) < 1/4:

| derived | value |
|---|---|
| label advance | m_f ≥ k_f + 1 |
| travel since own phase | 3/4 < f(V − S) |
| travel during x's step | 2/3 < f(V − T) |
| speed comparison | **8x < 3f** |
| f's next phase | f·W = m_f + 1/8 |

**Same mechanism (rule 22).** The same statement with the same constants (1/12 before the slow step, threshold 8/3) gives c's recapture at P in RecaptureCoreV2: instance (c, y, M, N, P), yielding 8y < 3c. The only changes are the labels and the source of the 1/12:

| instance | source of the 1/12 |
|---|---|
| (c, y, M, N, P) | c(N − M) < 1/12, from 3c < b |
| (f, x, S, T, V) | f(T − S) < 1/12, from 3f < c |

f is not slow relative to x (15x < 7f), so x and f do not form a slow-entry pair. The NativeMap slow-entry strip does not apply. f's travel during T→V has no upper bound from the history, and no strip is claimed.

## 3. f actually selected V → W (`actual_word_f_return_at_V`, via `selected_step_retains2`)

**Retention law.** `retained_with_budget` says: a reader with own phase at A₀, named cumulative travel g up to A, and s ≤ ρq stays clear through q's step A→B whenever g + ρ/4 ≤ 3/4. `selected_step_retains2/3` apply it to two or three readers in one actual selected step.

| reader | own phase | ratio used | cumulative travel at W |
|---|---|---|---|
| x | x·V = k + 1/8 | x ≤ 7f/15 | x(W − V) < 7/60 |
| y | y·P = n_y + 1/8 | y ≤ f/2 (from 14y < 15x < 7f) | y(W − P) < 10/21 + 1/8 = 101/168 |
| f | own opening | | clear |
| anchor, if active at V | | 1 < 3f | cleared by `retained_under_max` |
| any reader s active at V with s < 3f | | | cleared |

**Selector at W:**
- W is lonely, or the actual selector r satisfies r ∉ {f, x, y} and (r in way at V ⇒ 3f ≤ r);
- every active reader and every tie stays in the maximum;
- the join keeps a lonely W only when 7/8 ≤ W, since loneliness at any positive time is a witness; `NoFirstClear` removes it only inside (1/8, 7/8).

## 4. Actual continuations at W: the paid b/c handover pattern

The ratios come only from the history: 2y < f, 6y < c, 18y < b, 45x < 7c, 135x < 7b, 9f < b. Each step is an actual `IsMove` input.

| branch | theorem | f | x | y | other |
|---|---|---|---|---|---|
| W →c Z | `c_selected_at_W` (no c history used) | f(Z − W) < 1/12 | x(Z − V) < 7/45 | y(Z − P) < 9/14 | c's own phase at Z |
| then Z →b Q | `chain_c_then_b` (`b_after_c_step`) | f(Q − W) < 1/9 | x(Q − V) < 91/540 | y(Q − P) < 331/504 | c(Q − Z) < 1/12 |
| W →b Z | `b_selected_at_W` | f(Z − W) < 1/36 | x(Z − V) < 7/54 | y(Z − P) < 155/252 | c active at W is cleared (c < 3b); c can select at Z only if c was clear at W |
| then Z →c Q, c entering at b's opening | `chain_b_then_c` (`c_fresh_at_b_opening`) | 1/9 | 91/540 | 331/504 | c clear at W derived; strip k_c − 1/8 − 1/12 < c·W ≤ k_c − 1/8; 1/2 < b(Q − Z) |
| then Q →b Q′, b recaptured | `b_return_after_b_then_c` | 5/36 | 49/270 | 169/252 | needs b(Q − Z) > 3/4 |

Every budget is below 3/4. The anchor clause holds at each step: an anchor active before the step is cleared, since 1 < 3c and 1 < 3b.

**Terminal selectors:**

| after | Q (or Q′) is lonely, or the selector r satisfies |
|---|---|
| c→b | r ∉ {b, c, f, x, y} |
| b→c | r ∉ {c, f, x, y}; r = b only by recapture with b(Q − Z) > 3/4, then the b-return row applies |
| b→c→b | r ∉ {b, c, f, x, y} |

In each case the terminal is lonely or an anchor/outsider selector.

**Case tree in this branch** (assembled in prose; each node is a checked-shape theorem with explicit moves; the tree is not one Lean theorem):

| instant | lonely, or the selector is |
|---|---|
| W | c (row 1), b (row 3), or anchor/outsider [terminal] |
| Z after c | b (row 2), or anchor/outsider [terminal]; c and f are excluded by own phases |
| Z after b | c, fresh only (row 4), or anchor/outsider [terminal] |
| Q after b→c | b by recapture (row 5), or anchor/outsider [terminal] |
| Q after c→b, and Q′ | anchor/outsider [terminal] |

No step count, time cap or budget is used. Each bound is a named local travel bound attached to an actual move.

## 5. Rule 22: feature / forcing / mechanism

| item | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| f at T | f·T − k_f ∈ (1/8, 5/24) | own phase at S, 3f < c | own-opening retention (same as y at Q, LOW) |
| f at V | m_f ≥ k_f + 1, 8x < 3f | f(T − S) < 1/12, x(V − T) < 1/4 | SAME as c recaptured at P (identical constants) |
| f selected V→W | x and y kept | x ≤ 7f/15, y ≤ f/2 | SAME as c selected P→R (retention through a fast step) |
| c/b at W, Z, Q | five named readers kept | ratio chain 3f < c < b/3 | SAME as paid `c_then_b_step` |
| c fresh at Z (b opening) | strip below 1/12 under b's opening | 3c < b | NativeMap instance 4, (b, c, W, Z, Q) |
| b back at Q | b(Q − Z) > 3/4 | recapture threshold | map clause "fast reader recaptured only after travel > 3/4" |

No new mechanism type was needed for these rows.

## 6. Explicit complement (not covered)

1. **f clear at V.** f has phase k_f + 1/8 at S, and its travel over T→V has no upper bound from the history. The selector at V comes from NativeMap's dichotomy (r ∉ {x, y}), with f not active.
2. **f in way at V but another selector r′ at V.** f is in the maximum (nextOpening f V ≤ r′'s opening). Not analysed.
3. **Anchor/outsider selectors** at W, Z, Q and Q′. These are terminal alternatives here; their continuation is the next native interaction. When an outsider selects at W, b and c may still be active there; they stay in the maximum and are not claimed clear.
4. **Anchor beyond 7/8.** This is ZCode's route; a bound crossing 7/8 is not a new gap. Loneliness at Z, Q or Q′ is kept as a witness. The local continuation theorems do not invoke `NoFirstClear`.
5. **Strip occupancy** of c's entry at Z. Undecided; NOT EXCLUDED is not feasibility. No branch nonemptiness is claimed.
6. **Single assembled case-tree theorem.** Owed (§4).
7. **Supplied moves.** All of K→L through V→W, and the continuation moves, are inputs.

## 7. Physical application

Per-subject use consumes the retained positive distinct arrangement, d_min, normalised-image equality and time rescale, as in the paid Root1 consumer. Normalised readings may tie. No runner is stationary, and no universal membership is claimed.

## 8. Modules

| file | imports | declarations (each with `#print axioms`) |
|---|---|---|
| `ClaudeTailAfterXFastReturnDec4CoreV1.lean` | `ClaudeTailNativeRecaptureMapDec4CoreV1` | private helpers: `opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`, `clear_after_phase`, `recapture_window`, `int_step`. Public: `f_clear_at_T`, `old_reader_return_in_slow_step`, `retained_with_budget`, `selected_step_retains2`, `selected_step_retains3`, `actual_word_f_return_at_V`, `c_selected_at_W`, `b_after_c_step`, `b_selected_at_W`, `c_fresh_at_b_opening`, `chain_c_then_b`, `chain_b_then_c`, `b_return_after_b_then_c` |
| `ClaudeTailAfterXFastReturnDec4JoinV1.lean` | CoreV1, `ClaudeTailKFReturnDec4JoinV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | `actual_word_after_x_f_return_join` |

Engineering:
- `linarith only` throughout, with explicit `show` types for every budget;
- integer statements are spaced;
- no `sorry` or `admit`, and no new axioms;
- no comment line starts with `import`.

There is no imported recurrence, budget, time cap, floor or literature template.

SHA-256 hashes are owed to root; this tool set cannot compute them.

## 9. Owed

- Root serial compile, after NativeMapCoreV1 is accepted: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Independent maths and frame review.
