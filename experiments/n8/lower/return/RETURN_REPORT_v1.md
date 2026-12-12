# Brief D: the order-five return lemma: report (v1, 2026-12-12)

Producer output. It has not been through the lead's serial check or the independent reviewer, and nothing in it is accepted. Evidence levels: `[L]` checked Lean result (existing modules only; this report adds no Lean); `[P]` proof written out here; `[T exact]` exact finite computation (Fractions); `[OBS, float LP]` a floating-point LP used to steer; *open* means an obligation that is not discharged.

## 0. Result

**The pre-return bound is false, and so is the return lemma `R_i < (3/2)^{s_i}`.** `[T exact]` Exact counterexamples meet every hypothesis of the brief: four distinct readings, no move set by the slowest reading, no exit tie, and a landing equal to the brute-force first lonely instant. So the induction "while `R < 27/8` … the law keeps `R < 27/8`" does not go through. The landing can lie above `27/8`: on two explicit cells it approaches `31/9` (still below `4`).

| witness (readings `1, b, c, d`) | word (setter, lap) | failing return | `R_{i−1}` | `R_{i−1}/((22/27)(3/2)^3)` | `R_i` vs `27/8` |
|---|---|---|---|---|---|
| A: `1, 113/50, 337/100, 91/10` | `d2 c1 b1 d5 c2 d6` | move 5, `c`, separator `bd` | `20/7` | `80/77` | `R_5 = 1100/337 < 27/8` |
| A (same) | same | move 6, `d`, separator `c` | `1100/337` | `400/337` | `R_6 = 310/91 > 27/8` |
| B: `1, 227/100, 341/100, 181/20` | `d2 c1 d3 b1 c2 d6` | move 6, `d`, separator `bc` | `100/31` | `400/341` | `R_6 = 620/181 > 27/8` |

These readings come from an arrangement with positive, pairwise distinct speeds. For witness A take the subject at speed 1 and the others at `2, 163/50, 437/100, 101/10`; the readings are their differences from the subject, and the least of them is 1.

## 1. Frame contract and ledger

- **Brief**: `/private/tmp/claude-501/s/106533770926/scratchpad/brief_return.md`. All four parts of the frame contract are present. The entry is ChainBounds, `OrderFiveWindowN` and the word rules. The target is the pre-return bound, and the consumer is the induction to `27/8`, `exists_fixed_of_capped`, order-five existence and (C) of §18.6. The open premises are §4's hypothesis on `a`, ties, and the pre-return bound itself, which is `[T exact]` on samples only. One note: `ORDER5_DISPLACEMENT_v13.md` §6 records the return lemma as "withdrawn as the open item; not pursued". The brief reopens it. I worked to the brief and have not edited the note.
- **ESTABLISHED.md**: grepped. The PAID section (§2) contains no order-five item, so nothing here reproves a paid module. Nothing from RETIRED (§5) is cited.
- **Rules**: `RULES_n8_v6.md` was read in full. Rule 1 (positive speeds) is respected. The fixed point in §4 below comes from a proved move bound and not from assuming the cascade lands (rule 4). No fewer-runner theorem, literature proof or native order four is used (rule 3). All claims rest on exact arithmetic, and floats only steer (rule 2).

## 2. Definitions used (as in the brief)

Readings `a = 1 < b < c < d`. `R = 5t`. A reading `x` is in the way at `R` when `R·x mod 5 ∈ (−1, 1)`. Its lap `K` satisfies `R·x ∈ (5K−1, 5K+1)`, and its exit is `(5K+1)/x`. The cascade starts at `R_0 = 1` and moves to the largest exit among the readings in the way. The setter of a move is the reading whose exit it is. `s_i` is the number of distinct setters among moves `1..i`. A return is a move whose setter has set before. Its separator is the sequence of setters strictly between the two settings.

Lean entry used (existing, not re-checked here; cited by name): `TerminationFour.not_inWay_at_own_opening` (no repeat), `TerminationFour.return_lemma` (at `n = 5`, `3Q < 2P + 1`), `WordRules.no_return_after_faster` (W1), `WordRules.no_four_alternation` (W2), `ChainBounds.move_growth`, `ChainBounds.return_growth`, `ChainBounds.exists_fixed_of_capped`, `OrderFiveWindow.move_lt_three_halves`, all in `LonelyRunner/LonelyRunner/LRC/Cascade/SmallOrders.lean` and `LRC/Spec/OrderFiveWindowN.lean`.

## 3. Status by separator class

The brief's target is `R_{i−1} < (22/27)(3/2)^{s_{i−1}}`, which is `11/6` when `s = 2` and `11/4` when `s = 3`. The separator does not fix `s`. A one-letter separator by a slower reading can occur with `s_{i−1} = 2` and also with `s_{i−1} = 3`, so each class is split by `s`.

| returning reading | separator | `s_{i−1} = 2` | `s_{i−1} = 3` |
|---|---|---|---|
| `b` | `cd` | cannot occur (two other letters) | **open**: `R_{i−1} < 11/4`. Exact sample max ratio `51844/106029` (≈0.489). `[OBS, float LP]` sup ≈0.498 |
| `b` | `dc` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `6400/8943` (≈0.716). LP ≈0.739 |
| `b` | `dcd` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `123628/203093` (≈0.609). LP ≈0.691 |
| `c` | `b` | **proved [P]**: `R_2 < 11/6` (§4) | **open**: `R_{i−1} < 11/4`. Sample max `240/319` (≈0.752). LP ≈0.768 |
| `c` | `bd` | cannot occur | **refuted [T exact]**: witness A, move 5, `R_4 = 20/7 > 11/4`. On cell A, `R_4 = 26/d → 26/9` |
| `c` | `db` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `20000/20779` (≈0.963). LP sup = 1 (approached, at `c1 d2 b1 c2`, `(b, c, d) → (24/11, 4, 6)`) |
| `c` | `dbd` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `40877/66363` (≈0.616). LP ≈0.935 |
| `d` | `b` | **proved [P]**: `R_2 < 11/6` (§4) | **open**: `R_{i−1} < 11/4`. Sample max `2991/4378` (≈0.683). LP ≈0.880 |
| `d` | `c` | **proved [P]**: `R_2 < 11/6` (§4) | **refuted [T exact]**: witness A, move 6, `R_5 = 1100/337 > 11/4`. Fails on all of cell A (§5); sup there `121/36` |
| `d` | `bc` | cannot occur | **refuted [T exact]**: witness B, move 6, `R_5 = 100/31 > 11/4`. Fails on all of cell B; sup there `88/27` |
| `d` | `cb` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `30000/30943` (≈0.970). LP sup = 1 (approached, at `d1 c1 b1 d2`, `(b, c, d) → (24/11, 8/3, 4)`) |
| `d` | `cbc` | cannot occur | **open**: `R_{i−1} < 11/4`. Sample max `12800/16357` (≈0.783). LP ≈0.790 |

Each **open** entry states the full inequality left. For every arrangement with four distinct readings in which `a` sets no move `1..i`: if move `i` is a return of that reading with that separator and `s_{i−1} = 3`, then `R_{i−1} < 11/4`. Whatever the history before the earlier setting, none of these is proved. Since three classes fail, the induction to `27/8` cannot be repaired by proving the open ones.

"Sample max" means the exact maximum over the seeded samples of `return_classes_check_v1.out` (`[T exact]` on the samples only). "LP" means the `[OBS, float LP]` supremum over cells enumerated with readings at most 50 and words of at most 16 moves (`return_cells_lp_v1_d50.out`). It is identical to the run with readings at most 25 (§6). "Cannot occur": a separator with two different letters makes all three of `b, c, d` setters, so `s_{i−1} = 3`.

## 4. The proved parts `[P]`

**S2 (returns with `s_{i−1} = 2`).** Hypotheses: readings `≥ 1` with least reading 1 (four distinct, or with ties). The reading 1 sets no move `1..i`. Move `i` is a return and `s_{i−1} = 2`. Then:
1. `i = 3` and the word is `x y x` with `y` slower than `x`. The proof runs as follows. Moves `1..i` use two letters and never repeat consecutively (`not_inWay_at_own_opening`), so they alternate. If `i ≥ 4`, moves `i−3..i` read `y z y z` with `z` in the way at `R_{i−1}`, which W2 (`no_four_alternation`) forbids. Then W1 (`no_return_after_faster`) applied to `x y x` gives `y < x`.
2. The lap `P` of `x` at move 1 satisfies `P ≥ 2`. Here `y` is in the way at `R_1 ≥ 1` with `y > 1`, so its lap is `Q ≥ 1`. `return_lemma` at `n = 5` gives `3Q < 2P + 1`, so `P ≥ 2`.
3. `R_1 < 11/9`. At `R_0 = 1`, `x ∈ (5P−1, 5P+1)`, so `R_1 = (5P+1)/x < (5P+1)/(5P−1) ≤ 11/9`.
4. `R_2 < (3/2)·R_1 < 11/6 = (22/27)(3/2)^2` (`move_lt_three_halves`). **This is the pre-return bound for `s = 2`.**
5. `R_3 < 44/21`. The lap `K` of `x` at move 3 satisfies `K ≥ P + 1 ≥ 3` (from `x·R_2 > x·R_1 = 5P + 1`). By `move_growth`, `R_3 < R_2·(5K+1)/(5K−1) ≤ (11/6)(16/14) = 44/21 < 9/4`, so the return lemma also holds for `s = 2`.

The steps are composed from `[L]` lemmas; the composition itself is not in Lean. Check `[T exact]` (`return_s2_ties_check_v1.out`, seed 20261212): 119,986 four-distinct samples contain 2,363 returns with `s_{i−1} = 2`. Every one is `x y x` at moves 1 to 3 with `y` slower and `P ≥ 2`, and every one has `R_1 < 11/9`, `R_2 < 11/6` and `R_3 < 44/21`. The sample maxima are `11000/9003`, `1500/859` and `16000/9003`.

**T3 (three or fewer distinct readings: ties).** The distinct readings are `{1} ∪ Y` with `Y ⊂ (1, ∞)` and `|Y| ≤ 2`. This covers a subject whose four readings `|v_i − v_k|` include a tie. Claim: the cascade from `R = 1` stops within three moves, the reading 1 never sets a move, and the landing is `< 9/4`. That landing is the first lonely instant `≥ 1`.

Proof, by induction on the moves. While every visited `R < 4`, the reading 1 is clear (`1·R ∈ [1, 4]`), so setters lie in `Y`. A word over at most two letters with no repeat alternates, and a fourth move would give `y z y z`, which W2 forbids. A word of length 3 is a return with `s = 2`, so S2 gives `R_3 < 44/21`. Words of length at most 2 have `R < (3/2)^2 = 9/4`. So every visited `R < 9/4 < 4`, which keeps the induction going, and no fourth move exists. The fixed iterate is lonely and first by the existing `lonely_of_fixed` and `iterate_le_of_lonely`; no assumption that the cascade lands is used. Check `[T exact]` (same file): in 80,000 samples with at most three distinct readings, every cascade stops within 3 moves, 1 never sets a move, every landing is `< 9/4` (max `1200/539`), and every landing equals the brute-force first lonely instant.

So **with ties (at most three distinct readings) the slow window and a capped landing hold `[P]`.** The open existence-in-window question at order five is the four-distinct case only.

## 5. The counterexample cells: derivation, sups and rule 10

**Cell A, word `d2 c1 b1 d5 c2 d6`, instants `1, 11/d, 6/c, 6/b, 26/d, 11/c, 31/d`** `[P]` (derived by hand; sufficiency and necessity checked `[T exact]` in `return_cells_exact_v1.out`).
- In the way: `9 < d < 11` (lap 2 at `R = 1`); `4d/11 < c < 6d/11`; `b > 2c/3`; `4 < d/b < 13/3`; `9/26 < c/d < 11/26`; `29/11 < d/c < 31/11`.
- Clear: `c ≤ 4`, so `b` and `c` are clear at `R = 1`; `b ≤ 4d/11`; `d/c ≥ 8/3`, so `d` is clear at `6/c`; `b/c ≤ 9/11`, so `b` is clear at `11/c`. The remaining clearances follow from these.
- Consequences:
  - The `d`-return at move 6 has pre-instant `11/c ≥ 11/4`, because `c ≤ 4`. **So every arrangement in cell A violates the pre-return bound.** The sup of the pre-instant on the cell is `121/36`, from `c > 4d/11 > 36/11`.
  - The `c`-return at move 5 has pre-instant `26/d`, which exceeds `11/4` iff `d < 104/11`. The sup is `26/9`.
  - The landing is `31/d < 31/9`, and it exceeds `27/8` iff `d < 248/27`.
- All three sups are approached by an exact sequence with `d = 9 + 10^{−j}` (`return_counterexample_v1.out`).

**Cell B, word `d2 c1 d3 b1 c2 d6`, instants `1, 11/d, 6/c, 16/d, 6/b, 11/c, 31/d`** `[P]`, checked the same way.
- In the way: `9 < d < 11`; `4d/11 < c < 6d/11`; `7/3 < d/c < 8/3`; `d/4 < b < 3d/8`; `3/2 < c/b < 11/6`; `29/11 < d/c < 31/11`.
- Clear: `c ≤ 4`; `b ≤ 4d/11`; `b ≤ 2c/3`; `d/b ∈ (8/3, 19/6] ∪ [7/2, 4)`; `b/d ≤ 9/31` or `b/d ≥ 11/31`.
- Consequences: the `d`-return at move 6 has pre-instant `11/c ≥ 11/4` on the whole cell, with sup `88/27` (from `c > 3d/8 > 27/8`). The landing is `31/d < 31/9`.

**Rule 10.**
- (i) **Distinguishing feature.** `d` makes its first setting at lap 2 (`d ∈ (9, 11)`, near 9), not at lap 1. Then `c` and `b` make first settings at lap 1. `c`'s lap-2 exit `11/c` is a visited instant at which `d` is in the way at lap 6 (`11d/c ∈ (29, 31)`). In the `22/27`-tight family of the samples (`d1 c1 b1 d2 c2`), `11/c` was the landing.
- (ii) **What forces it.** The inequality chains above. `c ≤ 4`, needed for `c` to be clear at `R = 1`, forces `11/c ≥ 11/4` at the moment `d` returns. The lap-2 first setting of `d` costs only `11/d < 11/9` instead of `3/2`. The three later returns (`d5 c2 d6` in A; `c2 d6` after the `s = 2` return `d3` in B) multiply `R` by more than that saving returns: in A, `R_6/R_3 = 31b/(6d) → 31/24 > (27/8)/(8/3) = 81/64`.
- (iii) **Same mechanism?** All three refuted classes come from these two cells. In each, the `d`-return's pre-instant is `11/c` with `c ≤ 4`, and the cells differ only in how `d`'s lap-3 window is passed: clear at `6/c` in A, set at `6/c` in B. The `c`-return failure in A (`26/d > 11/4`) belongs to the same word. That one mechanism accounts for all of them is `[P]` for these two cells only. It is not known whether other cells fail through a different mechanism; the enumeration of §6 shows no other failing cell within its bounds.

Records this corrects (notes not edited, per the brief):
- `ORDER5_DISPLACEMENT_v13.md` §6, the window law "0 violations on 207,862 instants". That was a sample fact; the samples did not reach `d ∈ (9, 248/27)` with `c, b` as above.
- The same section's `[OBS, float LP]` "largest landing supremum 3.375 at `s = 3`". That was over 5,119 *sampled* cells. The enumeration here finds `31/9`.

## 6. Cell enumeration (steering only) `[OBS, float LP]`

`return_cells_lp_v1.py DMAX DEPTH` enumerates every cascade cell. A cell is the word with its laps and the lap of every clear reading at every visited instant. The enumeration covers `1 < b < c < d ≤ DMAX` and words of at most `DEPTH` moves, uses scipy/HiGHS, and excludes exit ties. For each return class it records the LP supremum of `R_{i−1}/((11/9)(3/2)^{s−1})`, which equals `R_{i−1}/((22/27)(3/2)^{s})`. It also records the LP supremum of each landing.

DMAX 25, DEPTH 14: 2,728 nodes. The class sups are as in the §3 table. The top landing sups are `31/9 ≈ 3.4444`, reached in cells A and B, then `27/8` (`d1 c1 b1`), then `121/36` (`d1 c1 b1 d2 c2`). The reading 1 sets no move in any cell.

DMAX 50, DEPTH 16: 24,857 nodes and 28,835 landing leaves. Every class sup and the top landing sup (`31/9`) are unchanged from DMAX 25. The next landings below `121/36` are `d2 c1 d3 b1 c2` (≈3.222) and `d3 c1 b1 d7 c2` (`22/7`, with `d` first at lap 3). These are consistent with the same lap-`P` first-setting mechanism at a larger `P`, which is `[OBS]` and not derived. No branch reached the depth limit in either run: there is no `depth` counter in the statistics line. The reading 1 sets no move in any cell.

These are floating-point steering results. The exact claims in this report rest only on §4, §5 and the exact witnesses.

## 7. What is established, and its complement

Established:
- `[T exact]` The pre-return bound and the return lemma `R_i < (3/2)^{s_i}` are false for four distinct readings (witnesses A and B). So the window law and the induction to `27/8` fail as stated.
- `[P]` (checked `[T exact]`) On cells A and B the pre-return bound fails for every arrangement, and landings in those cells approach `31/9`.
- `[P]` (checked `[T exact]`) The pre-return bound holds for every return with `s_{i−1} = 2`, the three classes `c|b`, `d|b`, `d|c`.
- `[P]` (checked `[T exact]`) With at most three distinct readings the cascade stops within three moves at a landing `< 9/4`.

Explicit complement (not established):
- Every `s_{i−1} = 3` class marked open in §3.
- Any cap below 4 on the visited instants for four distinct readings. The largest supremum seen is `31/9`, as `[OBS, float LP]` within the enumeration bounds and exact on cells A and B. It is not known whether `31/9` is the supremum over all arrangements, or whether some landing reaches `4`. If one did, the reading 1 could enter the way at `R ∈ (4, 6)`, and §4's hypothesis on `a` could fail.
- Order-five existence in the window, and (C) of §18.6, by this route. Both remain open for four distinct readings.
- Exit ties among in-way readings: when the setter is ambiguous, the classification by setter is undefined. The witnesses have no exit tie, which is asserted in the scripts.
- The `s = 3` classes are not split by history before the earlier setting.

What the consumer needs next: a proved uniform bound `C < 4` on every visited instant for four distinct readings. With it, the brief's induction (`a` clear while `R < 4`, setters among `b, c, d`) and `exists_fixed_of_capped` give the fixed point, the landing `< C` and (C) unchanged. Neither the law `(3/2)^s` nor the `22/27` pre-return slack can supply it. Any replacement has to account for a fast reading `d` whose first setting is at lap 2 and which returns at laps 5 and 6, or 3 and 6.

## 8. Artefacts, commands, environment

Directory `/Users/trentpalelei/Math Ex/experiments/n8/lower/return/`. Every script is run from that directory with `python3 -I <script> > <script stem>.out`:
- `return_counterexample_v1.py` → `.out`: full exact traces of witnesses A and B (every reading's `R·x`, status and lap at every instant), the brute-force first-lonely check, and the exact approach to the cell sups.
- `return_s2_ties_check_v1.py` → `.out`: S2 and T3, seeded.
- `return_classes_check_v1.py` → `.out`: per-class exact sample maxima, seed 4242, 149,949 samples (2 with an exit tie excluded).
- `return_cells_exact_v1.py` → `.out`: the cell A and B derivations, seed 9185, 319,875 triples.
- `return_cells_lp_v1.py 25 14 > return_cells_lp_v1_d25.out` and `return_cells_lp_v1.py 50 16 > return_cells_lp_v1_d50.out`: steering only.

SHA-256:
```
d468e51c2acd88c67d5ba63a187b650019922a48773e938cdc0b64854fe8a67a  return_counterexample_v1.py
dfe99188f906ee9d06f5aba23db58f02de9fb9fb29557c80a61cf9afe95ac2ae  return_counterexample_v1.out
42784c99b4d06f80f38ac8b9d00f8a3b57b23f4476911929b66ef338580daa11  return_s2_ties_check_v1.py
0259a20ef1e290876f3b210412dcda3565da4163315f0c69fbea78e73c399cf8  return_s2_ties_check_v1.out
4878c02cf3a108fdcdfca35cebdbdfea2ef5ae56b974b18e1be10ba8267df93b  return_classes_check_v1.py
0567948e964e5163a5e1df9afcf45ca56183674dc42466306ba1a4156ac45f57  return_classes_check_v1.out
335f9af3fc701e07dde639009974d70c4594a12e531be62622e6614af125ccbe  return_cells_exact_v1.py
e0437b73dd8594499f6bc32b1caf102a0c2957ce335446a26b60a0400ab74d42  return_cells_exact_v1.out
cbe1e3aac02c0312a7a2f380a15767dc34d042598fc05709c833d05e9495701d  return_cells_lp_v1.py
f23c5bcbfd1e87d7f82f25b41fbf9ea4dce6259e69576d4dbd3529748e7e6cec  return_cells_lp_v1_d25.out
f0a94a5df4a5bec8463e5b06cc6f730d8fd2a6f1020e47ad453e6e04b0735b3c  return_cells_lp_v1_d50.out
```

Owed: the CLAUDE.md `rules-auditor-v6` gate on this report. I could not run it (as a subagent I have no agent tool), so it falls to the lead.

Environment: macOS (Darwin 27.2.0), Python 3.14.3, `fractions.Fraction` for every exact claim; numpy 2.3.3 and scipy 1.17.0 (HiGHS) for the steering LP only.

Lean: none written. The brief allows Lean only once the case proofs are done; the target is refuted, so `LonelyRunner/LRC/Spec/OrderFiveReturnN.lean` was not created. Two candidates for a later Lean module are S2/T3 (they compose existing `[L]` lemmas) and a kernel check of witness A.
