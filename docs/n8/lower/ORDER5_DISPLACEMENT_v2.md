> **Superseded by `ORDER5_DISPLACEMENT_v3.md` (2026-12-12).** Retained unchanged below as the record.

# Order five: the displacement of the AP's isolation, located by the cascade (v2)

2026-12-12. v2 supersedes v1 (retained). v2 adds the slow window and stopping at a place (§6):
the per-move factor, short words and stopping at a given place in Lean, the window law, and the
one open lemma that both reduce to. Third rung of the lower-orders programme. Order three is resolved with nothing owed
(`ORDER3_DISPLACEMENT_v3.md`), and order four is closed in the displacement frame
(`ORDER4_DISPLACEMENT_v4.md`). This note opens order five. It records:
- the AP's global instants (in Lean);
- the exact outcome map;
- the landing as the first lonely instant (in Lean, through an existence theorem);
- the word grammar that the existing word rules force;
- the near-AP account.

§6 is the slow window and stopping; §7 lists what is open.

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
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderFiveWindowN.lean`, namespace
  `LRC.SpecN.OrderFiveWindow` (commit `4ec9cc76`). It contains `move_lt_three_halves`,
  `iterate_le_pow`, `third_iterate_lt`, `lands_at_place_five` and `window_of_place`, each with exactly
  the standard three axioms (`experiments/n8/lower/order5_window_axioms_v1.out`).
- Exact scripts in `experiments/n8/lower/`, each with a `.out`:
  - `order5_word_map_v1.py`: 102,196 triples, ties allowed;
  - `order5_grammar_v1.py`: 154,428 strict triples, including dense neighbourhoods of the
    long-word examples;
  - `order5_near_ap_v1.py`: 81 gap patterns, all five subjects;
  - `order5_near_ap_rule_v1.py`: the §5 rule against the cascade, 162 end cases;
  - `order5_window_law_v1.py`: the window law at 207,862 visited instants;
  - `order5_returns_v1.py`: every return move, by class.
- Exploratory (floating point, evidence only): `order5_cell_lp_v1.py` / `.out` (the supremum of the
  landing over 5,119 sampled cells, by linear programming) and `order5_sup_search_v1.py` / `.out`
  (a hill climb, which stops at local optima).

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
move.** This holds on the samples (§2); in general it is open (§6, the return lemma). The Lean docstring of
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

## 6. The slow window and stopping at a place

**One statement.** The cascade lands at the first lonely instant (§3). So the slow window
(`R* < 4`) and the place where the cascade stops are the same question: is the subject lonely at
some instant with `R ∈ [1, 4)`? In the owner's frame, stopping is stated as this place, not as a
count of moves.

**Stopping at a given place `[L]`.** Readings are taken in units of the slowest, so all are `≥ 1`.
- `lands_at_place_five`: if the subject is lonely at some `s ≥ 1/5`, the cascade from `1/5` reaches
  a fixed iterate. That iterate is lonely, and it is at or before every lonely instant `≥ 1/5`.
- `window_of_place`: if such an `s` is below `4/5` (`R < 4`), so is the landing.
- These use `exists_fixed_of_capped` and `iterate_le_of_lonely`, not `existenceAtN_five`. The
  stopping comes from the place.

**The per-move factor `[L]`.**
- `move_lt_three_halves`: while `t ≥ 1/5`, a move multiplies `R` by less than `3/2`. The reason is
  that a reading in the way at `R ≥ 1` has lap `k ≥ 1`, and its exit is below
  `R·(5k+1)/(5k−1) ≤ 3R/2`.
- `iterate_le_pow` and `third_iterate_lt`: the third iterate has `R < 27/8`. So every word of at most
  three letters lands inside the window.

**The window law.** Let `s_i` be the number of distinct setters among moves `1..i`.
- Law: `R_i < (3/2)^{s_i}` at every visited instant.
- First settings `[P]`: if the law holds before a first setting, it holds after, by
  `move_lt_three_halves`, because `s` grows by one.
- Returns: open.
- `[T exact]` on 207,862 visited instants (`order5_window_law_v1.out`): 0 violations. The largest
  ratio `R_i/(3/2)^{s_i}` is `40000/40001` at a first setting and `55000/55323` at a return.
- `[OBS, floating-point LP]` Over 5,119 sampled cells, the largest supremum of the landing, by
  number of distinct setters, is `1.500000`, `2.250000` and `3.375000` in floating point, at the
  words `d`, `dc` and `dcb` (`order5_cell_lp_v1.out`, last lines). These match `(3/2)^s` to six
  places. The ranking of cells comes from this floating-point LP.
- `[P]`, exact, for the two cells ranked highest by the LP:
  - **`dcb`, laps `(1, 1, 1)`.** The cascade lands at `6/b`. The in-way conditions give `d > 4`,
    `c > 2d/3` and `b > 2c/3`, so `b > 4d/9 > 16/9` and the landing `6/b` is below `27/8`. It is
    approached as
    `(b, c, d) → (16/9, 8/3, 4)`. Each reading enters the way exactly at the edge, and `R` grows by
    `3/2` three times.
  - **`dcbdc`, laps `(1, 1, 1, 2, 2)`.** The cascade lands at `11/c`, with `c > 9d/11` (from `c`
    being in the way at `11/d`, lap 2) and `d > 4`. So the landing is below `121/36`.
  - `[T exact]` Both bounds are approached. `order5_top_cells_v1.out` gives exact triples in each
    cell with the landing within `1.012·10⁻⁶` of `27/8` and within `6.722·10⁻⁷` of `121/36`, each
    equal to the first lonely instant.

**What the law gives, and what is missing.** If returns also obey the law, every landing has
`R* < (3/2)^3 = 27/8 < 4`. That gives the slow window and, by `window_of_place`, stopping at a place
inside the window, natively. The one open statement:

> **Return lemma (open).** If move `i` is set by a reading that has set before, then
> `R_i < (3/2)^{s_i}`.

Data on returns (`order5_returns_v1.out`, `[T exact]` on the samples):
- There are 116 return classes (reading, previous lap `P`, lap `K`, letters between).
- The instant just before a return is below `22/27·(3/2)^s`. The exact maximum of the ratio is
  `440000/540027`, against `22/27`. With `s = 3` the bound `22/27·27/8` is `11/4`.
- A lap-`K` return multiplies `R` by less than `(5K+1)/(5K−1) ≤ 11/9`.
- No reading whose first setting was at lap 1 returns at lap 3 or more (checked against the first
  setting's lap, 0 cases).

Each of these is a sample fact. A proof of the lemma has to explain why the cascade is below
`22/27` of the bound before a return, from the separator table (§4) and the lap arithmetic.

## 7. Open at order five

1. **The return lemma** (§6). It gives the slow window `R* < 27/8` and stopping at a place inside
   the window, without `existenceAtN_five`.
2. **Regions.** The order-four regions table has no order-five counterpart yet.
3. **Lean for §5.** The near-AP chain is `[P]` with the stated neighbourhood.

What carries upward: W1 and W2 are `[L]` for every `n ≥ 4`. A separator table at a higher order
would be derived the same way, under the same hypothesis on the slowest reading; that is not done
here. The summed handover bound `2j ≤ n − 2` (`[P]`, E1040 amendment 1) gives `j = 1` at order
five, which is W1. Whether a slower reading survives two faster exits at order five is not covered
by any rule here. The data show `b` returning after `cd`, `dc` and `dcd`, so it does not always
survive.
