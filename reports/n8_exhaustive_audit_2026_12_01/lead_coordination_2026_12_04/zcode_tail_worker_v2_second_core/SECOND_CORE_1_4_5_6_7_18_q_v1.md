Rules: 1, 6, 7, 8, 9, 13, 14, 15, 18, 19, 22.

# Second core, offsets (0; 1, 4, 5, 6, 7, 18, q), 51 ≤ q ≤ 56: the forced moves, exactly — 2026-12-04 — v1

ZCode tail worker, on the lead's followup of 2026-12-04. Scope: one physical family, by assignment. Subject 0; seven others at offsets 1, 4, 5, 6, 7, 18, q; speeds a + offset with a > 0; grid reference q = 51. The readings of the subject are {1, 4, 5, 6, 7, 18, q}. Not the universal tail; no population; no move or time cap; nothing compiled in Lean by me.
Grades: [L] a Lean statement read at the cited line, not re-checked here; [T n/N] a recorded test; [OBS] a reading. Paths under LonelyRunnerFresh/Fresh/.

## 1. The paid laws used
- [L] `label` (NativeEntryLabels.lean:10): `label x = ⌈x − 7/8⌉`. So `label x = n` exactly when n − 1/8 < x ≤ n + 7/8.
- [L] `opening` (FastestCaptureRetention.lean:9): `opening d N = (N + 1/8)/d`. [L] `labelledOpening` (NativeOneReaderDeformation.lean:11): `labelledOpening s U = opening s (label (s·U))`. In scaled time R = 8t its scaled value is (8·label(s·R/8) + 1)/s.
- [L] `physical_deformation_step` (NativeOneReaderDeformation.lean:179) and `insert_step` (:64): `step (insert s ds) U = max (step ds U) (labelledOpening s U)`. With s = q and ds the six others, the step of the full set is the larger of the others' step and the labelled opening of q.
- [L] `captured_opening` (:21): `InWay s U → nextOpening s U = labelledOpening s U`. [L] `clear_opening_le` (:14): `¬InWay s U → labelledOpening s U ≤ U`.
- [L] `unchanged_move_iff` (:68), `displacing_move` (:82), `union_move_iff` (:111): given `IsMove ds U B`, a reader s is passed by the move iff `label (s·U) + 1/8 ≤ s·B`.
- [L] `isMove_step` (Cascade.lean:268). [L] `isMove_self_iff` (Cascade.lean:225): fixed iff lonely. [L] `fixed_is_first_isolation` (Cascade.lean:415). [L] `cascadeFixes_iff_isolation` (Cascade.lean:430). [L] `isolatedAt_grid_iff` (Cycle.lean:675).

## 2. The derivation
Notation: scaled instant R = 8t. The phase of a reading d is d·R/8; d is in the way iff its phase is less than 1/8 from every lattice point. The six others are lonely at R = 1: phases 1/8, 1/2, 5/8, 3/4, 7/8, 1/4.
R = 1. q is in the way iff q/8 > 7 − 1/8, that is q > 55; at q = 55 its distance is exactly 1/8.
 - 51 ≤ q ≤ 55: lonely at R = 1, so the cascade fixes there (`isMove_self_iff`); for the integer q by `isolatedAt_grid_iff`, none of 1, 4, 5, 6, 7, 18, q being 0 mod 8. Zero moves.
 - 55 < q ≤ 56: label (q/8) = 7, the labelled opening is 57/q, and the others' step is 1/8. Move 1: to 57/q, set by q.
R = 57/q. q is at phase 57/8 = 7 + 1/8: on the boundary, clear. Reading 7 is at 399/(8q), and 7/8 < 399/(8q) < 1: in the way, label 1, opening 9/7. The others are clear; the closest is 1, at 57/(8q), which is at least 1/8 + 1/448. Move 2: to 9/7, set by 7.
R = 9/7. Reading 6 is at 27/28: in the way, label 1, opening 3/2. Reading 18 is at 81/28, distance 3/28: in the way, label 3, opening 25/18. q is at 9q/56: in the way iff 9q/56 > 9 − 1/8, that is q > 497/9 (at 497/9 exactly on the boundary); then label 9, opening 73/q, below 3/2 because q > 146/3. Readings 1, 4, 5, 7 are clear. The largest opening is 3/2. Move 3: to 3/2, set by 6, for every q in (55, 56].
 - Why reader 6 changes the continuation at 9/7: 6·9/56 = 27/28, within 1/28 of the lattice point 1; reading 6 entered its in-the-way zone at R = 7/6 and leaves at 3/2; its opening 3/2 exceeds 18's 25/18 and q's 73/q. The continuation at 9/7 does not depend on q; whether q is in the way there does (threshold 497/9), without setting the move.
R = 3/2. Reading 5 is at 15/16: in the way, label 1, opening 9/5. All others clear, q at 3q/16, between 10 + 5/16 and 21/2. Move 4: to 9/5, set by 5.
R = 9/5. Reading 4 is at 9/10: in the way, label 1, opening 9/4. Reading 18 is at 81/20, distance 1/20: in the way, label 4, opening 11/6. q at 9q/40, between 99/8 and 63/5: clear. Move 5: to 9/4, set by 4.
R = 9/4. Reading 7 is at 63/32, distance 1/32: in the way, label 2, opening 17/7. Reading 18 is at 81/16, distance 1/16: in the way, label 5, opening 41/18. q at 9q/32, between 495/32 and 63/4: clear. Move 6: to 17/7, set by 7.
R = 17/7. The six others are clear: 7 at 17/8 on the boundary; 6 at 51/28, distance 5/28; 18 at 153/28, distance 3/28; 1 at 17/56, 1/56 beyond 1/8. q is at 17q/56: in the way iff 17q/56 > 17 − 1/8 = 135/8, that is q > 945/17. The threshold is derived, not assumed.
 - 55 < q ≤ 945/17: lonely at 17/7. Fixed there, six moves. At q = 945/17 the phase is exactly 135/8: on the boundary, clear.
 - 945/17 < q ≤ 56: label 17, opening 137/q, above 17/7 because q < 959/17. Move 7: to 137/q, set by q.
R = 137/q. q is at 137/8 = 17 + 1/8: on the boundary, clear. The six others are clear; the closest is 7, at 959/(8q), whose distance from 2 is at least 1183/7560 (at q = 945/17), above 1/8. Lonely. Fixed there, seven moves.

Summary.
 - 51 ≤ q ≤ 55: fixed at R = 1 (t = 1/8).
 - 55 < q ≤ 945/17: 57/q, 9/7, 3/2, 9/5, 9/4, 17/7; setters q, 7, 6, 5, 4, 7; fixed at 17/7 (t = 17/56), six moves.
 - 945/17 < q ≤ 56: the same six, then 137/q set by q; fixed at 137/q (t = 137/(8q)), seven moves.
By `fixed_is_first_isolation` each fix is the first positive lonely instant. As q passes 945/17 upwards the first isolation passes from 17/7 to 137/q, which tends to 2329/945, that is 238/6615 above 17/7.

## 3. Endpoint and tie cases
- q = 55: boundary at R = 1 (distance exactly 1/8, and the condition is closed): fixed at R = 1. Just above: displaced.
- q = 56: phase exactly 7 at R = 1; label (7) = 7 since 55/8 < 7 ≤ 63/8: opening 57/56. The recorded trace of (1,4,5,6,7,18,56) agrees.
- q = 497/9: boundary at 9/7 (phase 71/8): clear there, and fixed later at 17/7. No tie at 9/7 anywhere in the interval: 73/q equals 3/2 only at q = 146/3 and 25/18 only at q = 1314/25, both outside.
- q = 945/17: boundary at 17/7: fixed there with six moves; just above, one more move. No tie at 17/7: 137/q equals 17/7 only at q = 959/17, outside.
- No ties at any other move: at 9/5 the openings are 9/4 and 11/6; at 9/4 they are 17/7 and 41/18; at 57/q, 3/2 and 137/q a single reader is in the way.

## 4. Verification
- [T 11/11] Exact evaluation of the cascade at q = 51, 53, 55, 55 + 1/1000, 497/9, 497/9 + 1/1000, 111/2, 945/17 − 1/1000, 945/17, 945/17 + 1/1000, 56: the instants, the readers in the way at each (at 9/7: {6, 18} up to 497/9, then {6, 18, q}; at 17/7: none up to 945/17, then {q}), the setters, the label formula for every setter's opening, and the fix as the first clear instant of the window agree with the table; checks (a) to (d) pass; the three thresholds are re-derived by exact arithmetic in the script. The derivation in section 2 is by inequalities in q over the whole interval; the eleven values check it and are not its basis. Artifact: second_core_exact_v1.py and SECOND_CORE_checks_v1.json.

## 5. Lean-ready statements, not compiled, for the lead's assignment
- In the form of GridTop54To56V1.lean with offsets (0, 1, 4, 5, 6, 7, 18, q) and grid index 51: the arrangement for a > 0 and 51 ≤ q ≤ 56; the disparities of subject 0; d_min = 1.
- 51 ≤ q ≤ 55: `LonelyAt` and `CascadeFixes` at 1/8.
- 55 < q ≤ 56, in t: step 1/8 → 57/(8q); there the readers in the way are {7}, step → 9/56; there {6, 18}, and also q if 497/9 < q, step → 3/16; there {5}, step → 9/40; there {4, 18}, step → 9/32; there {7, 18}, step → 17/56; there none if q ≤ 945/17 (fixed), or {q} with step → 137/(8q) if 945/17 < q, and there lonely (fixed).
- Consequence to state: `CascadeFixes (disparitySet v 0) (1/8)` for 51 ≤ q ≤ 56, hence `Isolation v 0` by `cascadeFixes_iff_isolation` with d_min = 1.

## 6. Not claimed
- No Lean compile by me. No statement about any other family. The move counts 0, 6 and 7 are facts of this family and not a cap. The grid reference q = 51 is covered by `isolatedAt_grid_iff` only at the level of this arrangement.
