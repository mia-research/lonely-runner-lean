# Order five: the displacement of the AP's isolation, located by the cascade (v1)

**Superseded by `ORDER5_DISPLACEMENT_v2.md` (same day): slow window and stopping at a place (§6).**

2026-12-12. Third rung of the lower-orders programme. Order three is resolved with nothing owed
(`ORDER3_DISPLACEMENT_v3.md`), and order four is closed in the displacement frame
(`ORDER4_DISPLACEMENT_v4.md`). This note opens order five. It records:
- the AP's global instants (in Lean);
- the exact outcome map;
- the landing as the first lonely instant (in Lean, through an existence theorem);
- the word grammar that the existing word rules force;
- the near-AP account.

§6 lists what is open.

Artefacts:
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderFivePlaceN.lean`, namespace
  `LRC.SpecN.OrderFivePlace` (commits `4e117f5f`, `5ade56c9`). It contains `clear_of_int_not_dvd5`,
  `ap_global_five`, `one_clear_five`, `bound_le_of_lonely` and `five_first_isolation`. Each uses
  exactly `[propext, Classical.choice, Quot.sound]`, as do the word rules `no_return_after_faster`
  and `no_four_alternation` (`experiments/n8/lower/order5_place_axioms_v2.out`).
- Already in the repo and used here:
  - `WordRules.no_return_after_faster` (W1) and `WordRules.no_four_alternation` (W2), both for
    `n ≥ 4`, and `TerminationFour.not_inWay_at_own_opening` (all in `LRC/Cascade/SmallOrders.lean`);
  - `LRC.SpecN.target_forms_agree` (`Spec/DoorsN.lean`);
  - `LRC.OrderFiveN.existenceAtN_five` (`Spec/RealFiveN.lean`).
- Exact scripts in `experiments/n8/lower/`, each with a `.out`:
  - `order5_word_map_v1.py`: 102,196 triples, ties allowed;
  - `order5_grammar_v1.py`: 154,428 strict triples, including dense neighbourhoods of the
    long-word examples;
  - `order5_near_ap_v1.py`: 81 gap patterns, all five subjects;
  - `order5_near_ap_rule_v1.py`: the §5 rule against the cascade, 162 end cases.

## 1. Objects at order five

A subject has four readings. In units of `d_min` they are `1 ≤ b ≤ c ≤ d`. Put `R = 5·d_min·t`.
- A reading `x` is in the way at `R` when `R·x` lies within 1 of a multiple of 5.
- Its exit (opening) at lap `k` is `(5k+1)/x`.
- The cascade starts at `R = 1`, moves to the largest exit among the readings in the way, and lands
  when no reading is in the way.

The slowest reading is clear while `R ∈ [1, 4]` (`one_clear_five`, `[L]`).

**The AP `[L]`** (`ap_global_five`). At speeds `s, s+1, …, s+4`, every runner is at distance at
least `1/5` from every other at `t = u/5`, for every `u ∈ {1, 2, 3, 4}`. These are the `φ(5) = 4`
global instants. At order four there were two (`u ∈ {1, 3}`).

## 2. The outcome map `[T exact]`

On every sampled triple, the cascade's landing equals the brute-force first lonely instant, and the
landing is lonely. The brute force enumerates every candidate left end `(5j+1)/x` in `[1, R*]`.

| run | triples | landing ≠ first lonely | largest `R*` | words | longest word |
|---|---|---|---|---|---|
| `order5_word_map_v1` (ties allowed) | 102,196 | 0 | `55/17` (word `dcbdc`) | 51 | 8 |
| `order5_grammar_v1` (strict `1 < b < c < d`) | 154,428 | 0 | `6875/2049` ≈ 3.3553 (word `dcbdc`) | 60 | 10 |

The slowest reading sets no move in either run, and no landing reaches `R = 4`. In the strict run,
every word of length 7 to 10 has its largest landing below `2.08` (float display of the exact values
in `order5_grammar_v1.out`). The lap of each move is not recorded in that run.

## 3. The landing is the first lonely instant `[L]`, existence imported from order five

`five_first_isolation`: take at most four positive readings, with least reading `a`. Some iterate `T`
of the cascade from `1/(5a)` has three properties:
- it is fixed;
- it is lonely;
- it is at or before every positive lonely instant.

The proof takes the existence of the fixed iterate from `existenceAtN_five` through
`target_forms_agree`. Leastness comes from `iterate_le_of_lonely` and `bound_le_of_lonely`.

Scope: this theorem gives no bound on the number of moves and no word. At order four the
corresponding fact came from the cascade itself (`four_stops_within_three_moves`) and then from the
view coordinates (`chain_places_general`). At order five, why the cascade stops, and where, is open
(§6).

## 4. The word grammar

The setters are `b < c < d` by speed. **Hypothesis for this section: the slowest reading sets no
move.** This holds on the samples (§2); in general it is open (§6, item 2). The Lean docstring of
`WordRules` states the same table under the same hypothesis ("with the nearest runner clear").

Three rules, each `[L]`:
- **No repeat:** a setter is not in the way at its own opening (`not_inWay_at_own_opening`).
- **W1:** `x y x` needs `y` slower than `x` (`no_return_after_faster`, `n ≥ 4`). This is the
  handover lemma: a reading at its own opening stays clear through one exit by a faster reading.
- **W2:** no `y z y z` (`no_four_alternation`, `n ≥ 4`).

**What separates two settings of the same reading `[P from L, under the hypothesis; T exact]`.**
Take the setters strictly
between two consecutive settings of `x`. They use only the other two letters, they have no repeats,
they contain no W1 pattern and no W2 pattern, and they are not empty. Those conditions leave:

| reading | separators the rules allow | count in `order5_grammar_v1` |
|---|---|---|
| `b` | `cd`, `dc`, `dcd` | 2, 12, 16 |
| `c` | `b`, `bd`, `db`, `dbd` | 431, 5301, 2236, 62 |
| `d` | `b`, `c`, `bc`, `cb`, `cbc` | 484, 332, 158, 7926, 20 |

Every allowed separator occurs, and no other separator occurs. The slowest settable reading `b`
returns only after a `d` and exactly one `c`.

**The grammar does not bound the word.** The word `(dcb)^k` passes all three rules for every `k`,
and `dcbdcbd` occurs (3 triples). So the rules explain the order of setters but not why the cascade
stops. That has to come from growth in `R` against a place where the subject is lonely. ChainBounds
(`return_needs_growth`, `return_needs_moves`) gives the growth a return needs, `[L]`
(`experiments/n8/lower/order5_chainbounds_axioms_v1.out`: standard three axioms).

## 5. Where the AP's isolation goes near the AP `[T exact; P]`

Scope: the gap ratios are within `±1/1000` of the AP for the exact check (81 patterns,
`order5_near_ap_v1.out`). The derivation below holds when, in units of the nearest gap, the readings
satisfy `b ∈ (19/10, 21/10)`, `c ∈ (29/10, 31/10)` and `d ∈ (39/10, 41/10)`.

- **Inner subjects are never displaced** (243 of 243). Their readings are close to `1, 1, 2, 3` or
  `1, 1, 2, 2`. All lie in `[1, 4]` at `R = 1`, so the subject is lonely at its own `1/5` instant.
- **In that neighbourhood, an end subject is displaced exactly when its span exceeds 4 times its
  nearest gap.** Equivalently `d > 4`, which is when `d` is in the way at `R = 1`.
  - With gaps `g1` (nearest), `g2`, `g3`, `g4` read outward, the word is `dcb` when
    `g1 + g2 > 2·g3`, and `dc` otherwise.
  - The landing is `t = 6/(5(g1+g2+g3))` for `dc`, next to the AP instant `2/5`, and
    `t = 6/(5(g1+g2))` for `dcb`, next to `3/5`.
  - The rule matches the cascade on all 162 end cases: 90 not displaced, 54 `dc`, 18 `dcb`
    (`order5_near_ap_rule_v1.out`, 0 mismatches).

Derivation, all laps `1`:
1. At `R = 1`, `d` reads `d ∈ (4, 41/10)`, so it is in the way. Its exit is `6/d ∈ (60/41, 3/2)`.
2. At `6/d`:
   - `c` reads `6c/d ∈ (174/41, 93/20)`, so it is in the way. Its exit is `6/c ∈ (60/31, 60/29)`.
   - `b` reads `6b/d ∈ (114/41, 63/20)` and `a` reads `6/d`, so both are clear.
3. At `6/c`:
   - `d` reads `6d/c ∈ (240/31, 246/29)` ⊂ `[6, 9]`, so it is clear.
   - `b` reads `6b/c ∈ (114/31, 126/29)` ⊂ `(1, 6)`, so it is in the way exactly when `3b > 2c`, that is
     `g1 + g2 > 2·g3`.
   - If `b` is clear, the cascade lands at `6/c` (word `dc`).
4. Otherwise `b` exits at `6/b ∈ (20/7, 60/19)`, and there every reading is clear:
   - `c` reads `6c/b ∈ (6, 9)`, because `b < c` and `2c < 3b`;
   - `d` reads `6d/b ∈ (80/7, 246/19)` ⊂ `[11, 14]`;
   - `a` reads `6/b`.

   The cascade lands at `6/b` (word `dcb`).

Compare order four, where a displaced end subject followed `srs` to the instant `u = 3`. At order
five, a displaced end subject lands next to `u = 2` or `u = 3`, according to the sign of
`g1 + g2 − 2·g3`.

## 6. Open at order five

1. **Why the cascade stops, and where.** The grammar (§4) does not bound the word. Existence is in
   Lean only through `existenceAtN_five` (§3). A mechanism that does not use it is open: a bound on
   the moves, or a place statement in view coordinates as at order four.
2. **The slow window.** In every sample `R* < 4` (largest `6875/2049`), so the slowest reading never
   sets a move. This is `[T exact]` on the samples and unproved. At order four the corresponding
   bound `R* < 3` was proved from the three-move chain.
3. **Regions.** The order-four regions table has no order-five counterpart yet.
4. **Lean for §5.** The near-AP chain is `[P]` with the stated neighbourhood.

What carries upward: W1 and W2 are `[L]` for every `n ≥ 4`. A separator table at a higher order
would be derived the same way, under the same hypothesis on the slowest reading; that is not done
here. The summed handover bound `2j ≤ n − 2` (`[P]`, E1040 amendment 1) gives `j = 1` at order
five, which is W1. Whether a slower reading survives two faster exits at order five is not covered
by any rule here. The data show `b` returning after `cd`, `dc` and `dcd`, so it does not always
survive.
