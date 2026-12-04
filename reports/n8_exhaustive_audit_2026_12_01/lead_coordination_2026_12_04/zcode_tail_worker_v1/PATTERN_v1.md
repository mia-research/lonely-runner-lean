Rules: 1, 6, 7, 8, 9, 13, 14, 15, 18, 19, 22.

# Pattern note, comparable family, delivered envelope — 2026-12-04 — v1

ZCode tail worker, packet 2 of lead_coordination_2026_12_04/GOAL_AND_PROCESS_v2.txt. Paths are relative to reports/n8_exhaustive_audit_2026_12_01. Script: lead_coordination_2026_12_04/zcode_tail_worker_v1/pattern_exact_v4.py. It reads the delivered run_v1 files of comparable_family_study_2026_12_04 and imports that study's functions; it enlarges no box; it calls the cascade on 22 tuples only, the misses of rule Rc (15 not traced by the study, 7 traced, all 7 agreeing).
Scope: A is 388,306 integer tuples with g4 ≤ 7; C is 474,437 half-integer tuples with h4 ≤ 9 (g4 ≤ 9/2). Every delivered tuple is window-clear, so none satisfies noBand; noBand-only lemmas apply to no row here. Nothing below is a survivor proof or a statement about tuples outside the two boxes. TailBelow17 is not addressed.
Grades: [L] a Lean statement read at the cited line, not re-checked here; [T n/N] a recorded test; [OBS] a reading; [OWED] needed and unsupplied.

## 1. The start instant, and the grid face
- [L] `isolatedAt_grid_iff` (LonelyRunnerFresh/Fresh/Cycle.lean:675): subject k of `v j = v₀ + idx j · d` is isolated at `a/(8 d)`, a a unit, iff no other index is congruent to `idx k` mod 8.
- [L] `isMove_self_iff` (LonelyRunnerFresh/Fresh/Cascade.lean:225): `IsMove ds t t ↔ LonelyAt ds t`.
- [T 298726/388306] A: no reading is 0 mod 8, so the tuple is isolated at R = 1 (t = 1/8, a = d = 1) and the cascade fixes at its start. Class K0.
- [T 89580/388306] A: some reading is 0 mod 8; not isolated at any integer grid instant: 83,746 with one such reading, 5,834 with two.
- [T 198794/474437] C: no h is 0 mod 8; isolated at R = 2 by the same criterion with d = 1/2, a = 1. [T 5706/474437] C: all h even and none 0 mod 16; isolated at R = 1 with d = 1. [T 275643/474437] C: some h is 0 mod 8; not isolated at any half-lattice grid instant (6,522 of them all even, 269,121 of mixed parity). [T 336413/474437] C rows clear at R = 1 (class K0).

## 2. The first displacement, from the definitions, tested on every row
Notation: scaled instant R = 8t; reading d is in the way on the open intervals ((8k−1)/d, (8k+1)/d); the signed class c of a reading at R = 1 is its phase d/8 written as c/8 with −4 < c ≤ 4 (half-integers allowed for C).
- D1 [T 388306/388306; 474437/474437] d is in the way at R = 1 iff |c| < 1.
- D2 [T 89580/89580; 138024/138024] if some reading is in the way at R = 1 the cascade's first target is T1 = 1 + tau, tau the largest of (1 − c)/g over those readings. For integer readings tau = 1/dmin, the smallest reading in the way: its opening is the largest.
- D3 [T 89580/89580; 138024/138024] a reading i is in the way at T1 iff the centered residue of c_i + g_i·tau mod 8 is below 1 in absolute value.
- D4 [T 627060/627060; 966168/966168] the first in-the-way interval of a reading after R = 1 is 1 + ((7−c)/g, (9−c)/g) for c ≥ 1 and 1 + ((−1−c)/g, (1−c)/g) for c ≤ −1; a reading with |c| < 1 leaves at 1 + (1−c)/g.
- [T 589/589; 673/673] T1 by D2 equals the second instant of every recorded trace.
- [L] `physical_step` (LonelyRunnerFresh/Fresh/NativeOneReaderDeformation.lean:165): `step (disparitySet v k) U = max (step (others v k a) U) (labelledOpening (reading v k a) U)`. [OBS] D2 is the form this takes when the others are lonely at the start, by `isMove_self_iff`. The join from these reading tuples to physical arrangements is not supplied; the relation is by form.
- [L] `fixed_is_first_isolation` (LonelyRunnerFresh/Fresh/Cascade.lean:415): a fixed point of the cascade from 1/(8m) is lonely and lies at or before every positive lonely instant.

## 3. What the start classes are, and what follows from them
- [T 388306/388306] A: K0 298,726 (nothing in the way at R = 1); K1 25,049 (the first target T1 is lonely); K2+ 64,531 (T1 is blocked). C: K0 336,413; K1 117,263; K2+ 20,761.
- [T 589/589; 673/673] on the traces K0 takes 0 moves, K1 takes 1, K2+ takes 2 or more. A: steps 2: 112, 3: 31, 4: 26, 5: 11, 7: 1, 13: 1. C: steps 2: 22, 3: 3.
- [T 90813/102496] A: of the readers blocking T1, those of class −1 (just below a lattice point at R = 1); every blocker is in its first in-the-way interval after R = 1. [T 32680/36454] A: single-blocker rows whose blocker is of class −1. Other single-blocker classes: −3 981, −2 606, −4 971, +3 717, +2 340, +1 159.
- [T 19976/20761] C: blockers in their first interval after R = 1; [T 785/20761] C: readings in the way at R = 1 and in the way again at T1 (class +1/2: 434, 0: 235, −1/2: 116). Single-blocker rows 19,476, class −1 in 5,679.
- [OBS] For integer readings, by D4 with tau = 1/dmin: a reading of class c blocks T1 iff 7 − c < g/dmin < 9 − c (c ≥ 1) or −1 − c < g/dmin < 1 − c (c ≤ −1). So class −1 blocks iff g < 2 dmin; class +1 iff 6 dmin < g < 8 dmin.
- [T 204/204; 180/180] the first move is always set by the reading on the lattice: index 5 in 147 and index 6 in 57 traces (A); 66 and 114 (C). [T 173/182] A: the second move is set by the top slow reading (index 4) in 173 of the 182 traces with two or more moves.

## 4. Place rules for the first clear instant R*
[PROVISIONAL: covering] Rc and Rd are length certificates; the claim each supports is: this tuple has a clear instant in [1,7] ∪ [9,15]. S5 is the clear set of readings g0 to g4; S6 that of g0 to g5.
- Ra, R* = 1: [T 298726/388306; 336413/474437].
- Rb, R* = T1 (K0 and K1 together): [T 323775/388306; 453676/474437]; otherwise T1 is blocked.
- Rc, the first component of S5 longer than 2/g5 + 4/g6: contains R* in [T 193196/388306; 474437/474437]; exists and contains a clear instant in [T 388284/388306; 474437/474437]; no such component in 22 rows of A, 0 of C.
- Rd, the first component of S6 longer than 2/g6: contains R* in [T 180001/388306; 437878/474437]; exists and contains a clear instant in [T 388306/388306; 474437/474437]. No row refutes either certificate.
- Cascade against the certificates (rule 8): the fix equals R* on every trace (recorded check b); the fix lies inside Rc's component in 221/589 and 673/673, before it in 361/589, with no such component in 7/589; inside Rd's in 191/589 and 629/673, before it in 398/589 and 44/673.
- [T 89580/89580; 138024/138024] every R* above 1 is an opening of at least one reading (g·R* ≡ 1 mod 8): of exactly one in 75,193 (A) and 138,024 (C), of two in 9,856, of three in 3,551; also an entry of another reading in 980 (A).
- [T 388306/388306; 474437/474437] the largest R* in each box: 289/80 for (1,3,4,5,7,18,80) and 10/9 for (2,2,2,2,8,45,111); no R* is 7 or more.

## 5. Exceptions, each with feature, forced witness or failure, same or different
- E1. The 22 rows where Rc has no component to certify (A only). (i) Slow tuple (3,4,5,7) or (4,5,6,7), the two slow tuples with the smallest longest component, 5/28, of the 195 in A; g5 is 18 or 19 and g6 is from 52 to 59, so 2/g5 + 4/g6 is at least 5/28. (ii) 20 are K0: clear at R = 1 by the grid criterion. 2 are K2+: (1,3,4,5,7,18,56) fixes at 25/18 after moves set by 56, 7, 18; (1,4,5,6,7,18,56) fixes at 137/56 after moves set by 56, 7, 6, 5, 4, 7, 56; checks (a) to (d) pass on both. Rd holds on all 22: the longest component of S6 is 5/36, 22/133 or 1/6 against 2/g6 at most 1/26. (iii) Same mechanism as the hits of the same start class; what fails is the hypothesis of Rc, a length, not the cascade. Artifact: PATTERN_Rc_misses_A_v4.json.
- E2. R* lies before the first component of S6 longer than 2/g6: 208,305 rows of A, 36,559 of C. (i) R* sits in a component of S6 no longer than 2/g6: a single point in 200,855 (A) and 21,117 (C) rows; R* is an opening of a reading. (ii) In K1 rows R* = T1, one forced move (D2). In the 398 (A) and 44 (C) traced rows the moves are recorded and pass check (d). In the 64,349 (A) and 20,736 (C) K2+ rows without a trace, the moves that lead to R* are not supplied: NOT UNDERSTOOD. (iii) On the traced rows the same maximum-opening step as everywhere; for the untraced rows: NOT UNDERSTOOD.
- E3. The longest cascades: (1,4,5,6,7,26,136), 7 moves, fix 5/2; (1,3,4,5,7,18,80), 13 moves, fix 289/80 (A); C's longest takes 3. (i) K2+, with a slow tuple of the edge. (ii) Every move passes check (d); why 7 and 13 moves are needed and not fewer: NOT UNDERSTOOD. (iii) Same step rule as all K2+ rows.
- E4. The edge, the 200 smallest clear lengths. (i) A: all 200 have slow tuple (3,4,5,7); clear lengths from 482/3045 to 1167/2485. C: (5,6,7,8) 163, (3,5,7,8) 27, (5,7,8,9) 9, (3,5,7,9) 1 (h1 to h4); from 5123/5642 to 48607/41790. (ii) Each component of the slow clear set of (1,3,4,5,7) is bounded by the exit of one slow reading and the entry of another; 8 are single points at odd integers; the other 8 have length 5/28 or 4/35; total 41/35. Why these tuples give the smallest sets and no others do: the minimum over the 195 slow tuples of the box by enumeration, no derivation: NOT UNDERSTOOD. (iii) Rc contains R* in 40, holds later in 153, has no component in 7; start classes K0 79, K2+ 121; steps 0: 79, 2: 87, 3: 13, 4: 15, 5: 5, 13: 1. The same start classes as the rest.

## 6. The root's own errors in this packet
- v1 kept the previous row's blocker list when the first target was lonely. v2 took the first target from the largest reading in the way (it is the smallest) and the in-the-way class as c = 0 (it is |c| < 1). v3 omitted the next interval of a reading already in the way (785 rows of C) and read the setters of trace entry n as those of move n (they make move n+1), dropping the first move. Twice an unpatched copy ran under the next name. Each was caught by its own test against the definitions or the traces; each is kept under a superseded_v*_ folder. The study's data were right throughout.

## 7. Not supported here
- Any tuple outside the two boxes; any real readings; any statement about noBand rows (there are none here); TailBelow17; the physical join.

## 8. Artifacts (lead_coordination_2026_12_04/zcode_tail_worker_v1/)
- pattern_exact_v4.py; PATTERN_summary_v4.json; PATTERN_rows_A_v4.tsv.gz and PATTERN_rows_C_v4.tsv.gz, one row per tuple; PATTERN_Rc_misses_A_v4.json and PATTERN_Rc_misses_C_v4.json, the 22 records with full traces; pattern_exact_v4.stdout.txt. Hashes are in the receipt.
