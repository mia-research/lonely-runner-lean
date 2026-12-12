# Order four: the displacement of the AP's isolation, located by the cascade (v4)

2026-12-12. v4 supersedes v3, v2 and v1 (all retained). v4 puts the regions table in Lean and gives
the slow window's link to the cascade in Lean, without the stopping bound (§4A, §4B, §6). v3
superseded v2 and v1. v2 added the closed-form word regions (§4A) and
the word set in Lean (§4). v3 adds the arrangement level in Lean (§1, §4) and the slow window as a
place statement (§4B). Second rung of the lower-orders programme. Order three is resolved with nothing owed
(`ORDER3_DISPLACEMENT_v3.md`). This note opens and closes order four. It records the exact outcome map, the
handover lemma (in Lean) and the word set derived from it. §6 records what is in Lean and what is graded
below `[L]`.

Artefacts:
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderFourWordsN.lean`, namespace
  `LRC.SpecN.OrderFourWords` (commits `824f0b6a`, `f9ca10f6`). Axioms of `clear_of_between_n`,
  `slower_clear_after_faster_exit`, `faster_after_slower_lands` and `word_set`: exactly
  `[propext, Classical.choice, Quot.sound]` (`experiments/n8/lower/order4_words_axioms_v2.out`).
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderFourPlaceN.lean`, namespace
  `LRC.SpecN.OrderFourPlace` (commit `9cb01d77`). Its eight declarations, including
  `ap_global_four`, `arrangement_four`, `arrangement_word_set`, `slow_coord_step`,
  `slow_window_two` and `slow_window_srs`, use exactly the standard three axioms
  (`experiments/n8/lower/order4_place_axioms_v2.out`; `slow_window_two` strengthened to state the
  `25/9` bound in commit `9ae1b0d0`).
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderFourRegionsN.lean`, namespace
  `LRC.SpecN.OrderFourRegions` (commits `367b5171`, `99056e56`). Its 15 declarations use exactly
  the standard three axioms (`experiments/n8/lower/order4_regions_axioms_v2.out`). A
  dependency-closure check (`experiments/n8/lower/order4_no_stopping_bound_v1.lean` / `.out`) shows
  that `chain_places`, `chain_places_general`, `chain_two_general` and `row_srs` do not use
  `four_stops_within_three_moves`. As a control, it reports `true` for `word_set`, which does use it.
- Exact maps: `experiments/n8/lower/order4_word_map_v1.py` / `.out` (44,507 reading pairs),
  `order4_word_stats_v1.py` / `.out`, `order4_near_ap_v1.py` / `.out`, and
  `order4_regions_check_v1.py` / `.out` (the closed-form regions against the cascade, 54,661 pairs).
- Already in the repo and used here: `TerminationFour.four_stops_within_three_moves` (the third
  iterate from the bound is fixed, and the slow reading reads less than `3/4` there),
  `TerminationFour.not_inWay_at_own_opening`, and `TerminationFour.four_first_isolation`.

## 1. Objects at order four

A subject has three readings. In units of `d_min` they are `1 ≤ r ≤ s`, where `r` is the middle
reading and `s` the fast reading. An inner subject of the AP has two equal readings, so `r = 1`. The
cascade coordinate is `R = 4·d_min·t`. A reading is in the way when `R·x` lies within `1` of a
multiple of `4`. Its exit is `(4k+1)/x`. The start is `R = 1`, and the slow reading's clear window
is `R ∈ [1, 3]`.

AP: speeds `s₀, …, s₀+3`. End subjects have readings `1, 2, 3`; inner subjects have `1, 1, 2`. At
`R = 1` every reading is clear: `1` and `3` sit on their boundaries and `2` sits at the centre of its
arc. The global instants are `t = 1/4` and `t = 3/4`, the two units of `ℤ/4` (`φ(4) = 2`). `[L]`
(`ap_global_four`).

## 2. The outcome map `[T exact]`

On 44,507 exact pairs `(r, s)` (a grid of step `1/20` up to 12, plus 20,000 random rationals), the
cascade's word is the sequence of readings that set its moves. Six words occur:

| word | count | sup of landing `R*` seen |
|---|---|---|
| `−` (no move) | 13,194 | 1 |
| `s` | 10,789 | 1.6665 |
| `r` | 10,525 | 1.6662 |
| `rs` | 6,059 | 2.1166 |
| `sr` | 2,244 | 2.2956 |
| `srs` | 1,696 | 2.9995 |

The slow reading never sets a move. In every sample the landing equals the brute-force first lonely
instant. Lap patterns are in `order4_word_stats_v1.out`. In `srs` the most frequent is `(1, 1, 2)`,
which is also the pattern of the sup.

## 3. The handover lemma `[L]`

`slower_clear_after_faster_exit` holds for every `n ≥ 4`. Suppose a reading `x` is at its own
opening at `t` (`x·t = P + 1/n`), and a reading `y ≥ x` is in the way at `t`. Then at `y`'s opening
`t'`, `x` is clear.

Mechanism. `y` exits after moving less than `2/n`. `x` moves `x/y` times as far, so less than `2/n`.
Starting from the left end of its clear arc, `x` stays inside the arc, whose length is `1 − 2/n`,
since `2/n ≤ 1 − 2/n` when `n ≥ 4`.

At order four the clear arc has length exactly `2/4`, which is the supremum of the exit distance.
At order three the lemma's hypotheses do not suffice. Exact witness
(`experiments/n8/lower/order3_handover_witness_v1.out`): `x = 4/3`, `y = 5/3 + 1/100`, `t = 1`. Here
`x` is at its opening with lap 1, and `y` is in the way near 2. At `y`'s opening, `x` reads `≈ 1.856`,
which is blocked. `[T exact, one witness]` Order three's own handover does not meet this case: there
the slower reading is the slow reading, at lap 0, and `place_B` gives its clearance directly.

## 4. The word set `[L]` (`word_set`), from three facts

1. **The slow reading never sets a move** `[L + one line]`.
   `four_stops_within_three_moves` gives `m·T < 3/4` at the landing `T`. Every visited instant lies
   between the start (`m·t = 1/4`) and `T`, because moves never go back (`le_move`). So the slow
   reading lies in `[1/4, 3/4)` at every visited instant, which is its clear arc.
2. **A setter is clear at its own opening** `[L]` (`not_inWay_at_own_opening`).
3. **The handover lemma** (§3) `[L]`.

Scope: the three facts are about the cascade on a Finset of at most three positive readings. At
arrangement level, `arrangement_word_set` `[L]` shows that a subject's `diffSet v k` (the
repository's reading set, via `lonelyAt_iff_lonely_diffSet`) meets `word_set`'s hypotheses.

So, after the start, every visited instant is the opening of the reading that set it. Only `r` and
`s` set moves (fact 1), and consecutive setters differ (fact 2).

Now suppose `s` sets a move right after `r`. At `s`'s opening:
- `r` is clear by fact 3, with `x = r` at its opening and `y = s ≥ r`.
- `s` is clear by fact 2.
- `m` is clear by fact 1.

So the cascade lands. **A move by the faster reading after a move by the slower reading is
terminal.** The words are therefore alternating words over `{r, s}` in which `rs` can appear only at
the end. That leaves exactly `−, r, s, rs, sr, srs`, and all six occur (§2).

In Lean this is `word_set`. For a Finset of at most three positive readings with slowest `a`, started
at `1/(4a)`, the chain is one of the following.
- `t₁ = t₀` (no move).
- A first setter `x₁ ≠ a`, at its opening, and then:
  - `t₂ = t₁`; or
  - a second setter `x₂ ∉ {a, x₁}`, at its opening, and then:
    - if `x₁ < x₂`, then `t₃ = t₂` (`rs` is terminal);
    - if `x₂ < x₁`, then `t₃ = t₂`, or `t₃` is `x₁`'s opening and is fixed (`srs`).

The terminal step is `faster_after_slower_lands` `[L]`. The reverse step, `r`
after `s`, is not terminal: `s` is faster, so the lemma does not protect it, and `s` returns in
`srs`.

**The place.** The landing is the opening of the last setter `d` at its lap `k`, so
`t* = (4k+1)/(4d)`. Equivalently, it is the class-1 instant of the view through the last setter, with
unit `d/(4k+1)`. In that view the last setter sits on residue 1 with deviation 0. For a Finset of at most three positive readings, the landing is the first lonely instant `[L]`
(`four_first_isolation`). At arrangement level it is `[L]` (`arrangement_four`): for every
injective `v : Fin 4 → ℝ` and every subject, the landing `T` is positive, the subject is lonely at
`T` (`LonelyAt`, the predicate of `LonelyRunnerAtN 4`), at no earlier positive instant, and
`a·T < 3/4`.

## 4A. The six regions in closed form `[L]` (`row_*`; `T exact` agreement)

Write `B = ⋃_{k ≥ 1} (4k−1, 4k+1)` for the readings in the way at `R = 1`. For `x ∈ B`, write `κ(x)`
for its lap (the `k` with `x ∈ (4k−1, 4k+1)`). The next setter is always found in the same way: take
the current setter's opening and read the other fast reading in that setter's view. If its coordinate
there is in `B`, it is in the way and sets the next move.

| word | region in `(r, s)`, `1 ≤ r ≤ s` | place `R*` |
|---|---|---|
| `−` | `r ∉ B` and `s ∉ B` | `1` |
| `s` | first setter `s` (lap `a = κ(s)`), and `u = (4a+1)r/s ∉ B` | `(4a+1)/s` |
| `sr` | first setter `s`, `u ∈ B` (lap `b = κ(u)`), and `w = (4b+1)s/r ∉ B` | `(4b+1)/r` |
| `srs` | first setter `s`, `u ∈ B`, `w ∈ B` (lap `c = κ(w)`) | `(4c+1)/s` |
| `r` | first setter `r` (lap `b = κ(r)`), and `v = (4b+1)s/r ∉ B` | `(4b+1)/r` |
| `rs` | first setter `r`, `v ∈ B` (lap `c = κ(v)`) | `(4c+1)/s` |

**First setter.** If only one of `r, s` is in `B`, that one sets first. If both are, the larger exit
`(4κ(x)+1)/x` wins. That exit is `1 + ε_x/x`, where `ε_x = 4κ(x)+1 − x ∈ (0, 2)` is the reading's
distance to its own exit. So **the reading with the larger relative distance to its exit sets
first**. If the two exits are equal, both readings reach their openings together and the cascade
lands there after one move.

**Why the table has no further rows.** The rows stop where `word_set` says they must. After `s`, only
`r` can be in the way. After `sr`, only `s` can be. After `rs` or `srs`, nothing can. The conditions
`u ∈ B`, `w ∈ B` and `v ∈ B` are exactly in-the-way tests in the current setter's view. The lap of
each coordinate is the lap of the next opening.

**The view coordinates move by bounded factors.** For example, in the `s` row the middle reading's
coordinate goes from `r` to `u = (4a+1)r/s`, which lies in `(r, r·(4a+1)/(4a−1))`, so it grows by a
factor of less than `5/3`.

Exact check (`order4_regions_check_v1.out`): the table's word and place against the D3 cascade on
54,661 pairs (a grid, 30,000 random rationals, and boundary values at `4k ± 1` with offsets of
`±10⁻⁵`). Result: 0 disagreements, including 108 exit ties, all of which land after one move.
Grade: `[L]`, one theorem per row. The statements are in units of the slowest reading,
`ds = {1, r, s}` with `1 < r < s`, from `t₀ = 1/4`.
- `row_none`, `row_s`, `row_sr`, `row_srs`, `row_r` and `row_rs` each take that region's conditions,
  written as the cascade's own in-the-way tests at the visited instants. Each concludes every
  intermediate move and the fixed landing.
- The first setter's condition is `first_s` / `first_r`: the larger exit wins, with ties going to `s`.
- `move_eq_of_max` is the max-exit rule as an equation.
- `move_image_mul` (the cascade commutes with scale, at every `n`) carries any row to readings
  `{a, ax, ay}` by one rewrite. That rewrite is `[P]` per row; `chain_places_general` carries it out
  in Lean for the landing.

The agreement with the cascade on 54,661 pairs is `[T exact]`. The case of two readings `{1, s}` is
`chain_two` / `chain_two_general` `[L]`.

## 4B. The slow window as a place statement `[L]`

Fact 1 in §4 used the bound `m·T < 3/4` from `four_stops_within_three_moves`. Here is the reason in
view coordinates. Take units of the slow reading (`m = 1`, `R = 4mt`). At the opening of a setter
`x` at lap `k`, the slow reading's coordinate in the view through `x` is `R = (4k+1)/x`. It is clear
iff that coordinate lies in `[1, 3]` mod 4. Along these chains it starts at `1` and stays below `3`
(below), so there the condition is the interval `[1, 3]` itself. The coordinates are the cascade's: `nextOpening_eq` gives each
landing as `(4k+1)/x`. The link is `[L]`:
- `chain_places` (units of the slowest reading) and `chain_places_general` (readings `0 < a < x < y`,
  bound `1/(4a)`) state that the cascade's third iterate `T` is fixed and lonely, that `a·T < 3/4`,
  and that `T` is the bound or an opening of `x` or `y`.
- Their proofs take the slowest reading's clearance at every visited instant from the inequalities
  below, not from `four_stops_within_three_moves` (dependency check above).
- Two readings: `chain_two_general`.

- **One move multiplies the coordinate by less than `5/3`** (`slow_coord_step`). An in-way reading
  at lap `k ≥ 1` has `x·R > 4k − 1`, so its exit is `(4k+1)/x < R·(4k+1)/(4k−1) ≤ 5R/3`.
- **Words of one or two moves** (`slow_window_two`). From `R = 1` the coordinate stays in
  `(1, 25/9)`, inside the window.
- **The word `srs`** (`slow_window_srs`). The bound `(5/3)³` exceeds 3, so the factor argument alone
  does not close this word. The third setter is the first setter `s` returning, so its landing
  `(4c+1)/s` is compared with `s`'s own first lap `a`:
  - `r`'s coordinate in `s`'s view, `(4a+1)r/s > 4b − 1`, gives `s/r < (4a+1)/(4b−1)`;
  - so `s`'s coordinate in `r`'s view, `(4b+1)s/r`, is below `(5/3)(4a+1)`;
  - so its lap satisfies `3c < 5a + 2`, which for integers with `a ≥ 1` is `c ≤ 3a − 1`;
  - with `s > 4a − 1`, that gives `4c + 1 ≤ 12a − 3 < 3s`.

**The tight case is the AP.** `[P]`, from the bounds inside `slow_window_srs` (`3c < 5a + 2` and
`s > 4a − 1`), and not a Lean statement:
- `(4c+1)/s < (4⌊(5a+1)/3⌋ + 1)/(4a − 1)`;
- for `a = 1` this is `c ≤ 2` and `(4c+1)/s < 9/s < 3`;
- for `a ≥ 2` it is at most `13/7`.

So the coordinate approaches `3` only with `a = 1`, `c = 2` and `s → 3⁺`. That is the AP's end subject
with its fast reading displaced up (§5), whose landing `9/s` tends to `R = 3`, the AP's `u = 3`
instant, without reaching it. The edge of the slow window is the AP's second global instant. The
largest `srs` landing in the finite sample of §2 is `R* ≈ 2.9995`, with laps `(1, 1, 2)` and
`s ≈ 3.0004`, which fits this case. `[T exact sample]`

## 5. Where the AP's isolation goes `[T exact; P]`

`order4_near_ap_v1.out` covers all 27 sign patterns of gap deviations `±1/1000` on all four
subjects.
- **Inner subjects are never displaced.** Their readings are close to `1, 1, 2`, which are clear at
  `R = 1` on both sides. They stay at their own `1/4` instants.
- **Scope of the next statement:** the neighbourhood is the one checked, with every gap ratio
  within `±1/1000` of the AP (27 sign patterns, `order4_near_ap_v1.out`), and the derivation below
  assumes `s = 3 + e` with `e > 0` small and `r` near `2`. Its size beyond that is not determined.
- **In that neighbourhood, an end subject is displaced exactly when its span exceeds 3 times its
  nearest gap.** Its fast
  reading then crosses its boundary at `3` into the way. The chain is always `srs` with laps
  `(1, 1, 2)`, and it lands at `t* = 9/(4·span)`, which tends to `3/4` as the span tends to 3.

Derivation of the chain, for `s = 3 + e` with `e > 0` small and `r` near `2`:
1. `s` is in the way at `R = 1` (lap 1). Its exit is `5/s ≈ 5/3`.
2. There `r` reads `5r/s ≈ 10/3`, which is within 1 of 4, so `r` is in the way (lap 1). Its exit is
   `5/r ≈ 5/2`.
3. There `s` reads `5s/r ≈ 7.5`, which is within 1 of 8, so `s` is in the way (lap 2). Its exit is
   `9/s`.
4. At `9/s` the cascade lands (§4: `rs` is terminal).

So the AP's `u = 1` isolation is lost, and the isolation goes to the left end of the lonely component
at the AP's other unit instant, `u = 3`. This is the same pattern as order three, where one move took
the end subject next to `u = 2 = −1 mod 3`. At order four it takes three moves, because the middle
reading is in the way at the fast reading's first opening.

## 6. Status: order four closed in the displacement frame

In Lean, axiom-clean:
- the AP's global instants (`ap_global_four`);
- the handover lemma (`slower_clear_after_faster_exit`);
- the word set (`word_set`, `arrangement_word_set`);
- the six regions and their places (`row_*`);
- the landing as the first lonely instant at arrangement level (`arrangement_four`);
- the slow window as a place statement, with the cascade's arrival at a place, without the stopping
  bound (`chain_places_general`, `chain_two_general`).

Graded below `[L]`:
- the near-AP account (§5), `[T exact; P]`;
- the tight-case analysis (§4B), `[P]`;
- the sample maximum of the `srs` landing coordinate (`2.9995`), `[T exact]` on its sample.

Formalisation-only items, not mathematical gaps:
- an arrangement-level theorem free of the stopping bound would need `diffSet v k` presented as
  ordered readings `a < x < y` (or `a < y`). `arrangement_four` already gives the arrangement-level
  landing, through `four_first_isolation`;
- per-row rescaling of the `row_*` theorems by `move_image_mul`.

What carries upward: the handover lemma holds at every `n ≥ 4`, and the arc gets longer relative to
an exit as `n` grows (`1 − 2/n` against `2/n`). Summing the lemma's bound over consecutive exits by faster readings: a slower reading at its own
opening stays clear through `j` of them when `2j/n ≤ 1 − 2/n`, that is when `2j ≤ n − 2`. This is
`[P]`; the `j = 1` case is the Lean lemma. It gives `j = 1` at orders four and five, `j = 2` at six
and seven, and `j = 3` at eight. How the word grammar changes at order five is **open**. It is
the question for order five.
