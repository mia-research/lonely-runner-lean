# Order five: the displacement of the AP's isolation, located by the cascade (v14)

2026-12-12. v14 supersedes v13 (retained). **v14 changes.** §25: an attempt on closedness (C) through the return lemma of
§6. The window law and the return lemma are refuted by exact counterexamples; §6's "0 violations" and "largest supremum 3.375"
are corrected; with at most three distinct readings the landing is below `9/4` [P]. Owner, chat 2026-12-12: *"Yes prove finitesness
and then oreder-five closedness"*. Artefacts: `experiments/n8/lower/return/`. Log E1061.

v13 superseded v12 (retained). **v13 changes.** §24: the class left by §22–§23 (a
consecutive-valuation component of four or more readings below the top window) studied exactly:
census, what forces the top-scale covering, where the isolation goes, and a complete finite check for
readings with every valuation `≤ 4`. Owner, chat 2026-12-12: "Study 4+ low components". Artefacts
added in `experiments/n8/lower/`: `low_component_census_v1.py`, `low_component_covered_v1.py`,
`low_component_covering_v1.py`, `low_component_exceptions_v1.py`, `low_component_random_v1.py`,
`scale_cover_k1_complete_v1.py`, `scale_cover_complete_v1.c` (each with its `.out` files).

v12 superseded v11 (retained). **v12 changes.** §23: Lean module
`LonelyRunner/LRC/Spec/DyadicSubjectN.lean` (nested repo commit `e62f44bc`), the two bridges that
§22.3 left `[P]`. Owner, chat 2026-12-12: "Lean the subject bridge". No new scripts.

v11 superseded v10 (retained). **v11 changes.** §22: Lean module
`LonelyRunner/LRC/Spec/DyadicScaleN.lean` (nested repo commit `81faa492`), two sufficient existence
theorems at order eight for integer readings, from five further owner-supplied external notes ("What
the 104 rational-wall exceptions actually do", "Phi-eight scale lifting and missing-sign classes",
"Cascade first landing versus later relay words", "Three-exception dyadic window and period-crossing
obstruction", "Perfect four-way tilings and separated valuation layers", `~/Downloads`, read
2026-12-12). §20's near-miss reading is corrected in §22.4. Artefact added:
`experiments/n8/lower/dyadic_scale_notes_check_v1.py` (with `.out`).

v10 superseded v9 (retained). **v10 changes.** §21: Lean module
`LonelyRunner/LRC/Spec/UnitResidueNbhdN.lean` (nested repo commits `9ffe81d1`, `c41c7567`), the
neighbourhood statements owed at the end of §20, at every order `n ≥ 3`. Owner, chat 2026-12-12:
"Lean the neighbourhoods". No new scripts.

v9 superseded v8 (retained). **v9 changes.** §20: Lean module
`LonelyRunner/LRC/Spec/UnitResidueWallsN.lean` (nested repo commit `e57f3d22`), six results at
every order `n`; two further owner-supplied external notes ("Collision-wall entry relays and the
remaining modular obstruction", "Eight-runner rational-wall relay on a distant path", `~/Downloads`,
read 2026-12-12) checked. Artefact added: `collision_wall_notes_check_v1.py` (with `.out`).

v8 superseded v7 (retained). **v8 changes.** §18.4 gains the rule-10 reading of its two
walls and of the external notes' seventh wall. §19: three further owner-supplied external notes
("Phi-n unit-residue local bridge", "Rational-path torus bridge and finite resonance reduction",
"Boundary-skeleton bridge for rational paths", `~/Downloads`, read 2026-12-12) assessed; the
unit-residue theorem re-derived and checked; the torus notes placed against the owner's rules.
§18.6's closedness part is placed against the framework (owner question, 2026-12-12). Artefacts
added: `order5_caseB_walls_v1.py`, `unit_residue_grid_check_v1.py` (each with `.out`).

v7 superseded v6 (retained). **v7 changes.** §18: the relay lemma split into a local
part (W, robustness) and a closedness part (C). New: the wall criterion in log-rates, the mirror
pairing of commensurable walls, and an exact audit of every commensurable reading vector up to 60.
Two further owner-supplied external notes ("All-residue-grid neighbourhood and all-touch audit",
"Terminal walls and resonant no-gap relays", `~/Downloads`, read 2026-12-12) are checked where used.
Artefacts added: `order5_wall_notes_check_v1.py`, `order5_integer_walls_v1.py` (each with `.out`;
`order5_integer_walls_v1_n60.out` for the bound 60).

v6 superseded v5 (retained). **v6 changes.** §13's consequence is corrected (owner,
2026-12-12): the grid-from-word construction presupposes the target's word, but the owner's route
runs the other way, from a proved global isolation forward along the path, and does not. §17 states
the route, tests it on the 334 targets, and names the one lemma it needs. §16 records the owner's
ruling on native order four. Artefacts added: `order5_relay_cover_v1.py`, `order5_relay_detail_v1.py`
(each with `.out`).

v5 superseded v4 (retained). **v5 changes.** The owner supplied six notes from another
agent (files in `~/Downloads`, read 2026-12-12: "Order-five window reduction proof", "Lap words,
later isolations, and global-class births", "Which global isolation does each order-five path
reference", "Order-five relay mechanism and exceptions", "Reverse trace from an arbitrary order-five
arrangement", "General lap-word geometry and multi-stage relays"). Their statements are re-derived or
re-checked here before use, with our own scripts; their own counts that are not re-checked are
marked as theirs. New: lap words and word cones (§12); every isolation is a displaced global
isolation (§13); the component rule, which explains all 13 long-word triples (§14); the relay
examples (§15); where "why a lonely opening remains" stands (§16). §11's sentence on splitting is
corrected, and §7 is updated.

v4 superseded v3 (retained). **v4 changes (owner, chat 2026-12-12: "Its not just AP,
its any global isolation which is phi(n)"; "given AP is scale invariant we need to make sure we
aren't just testing the same thing").** The starts of the displacement are now φ(5) global
isolations, not only the AP: for each target, the nearest primitive one at each scale tried, end
subject only (§10); the grid paragraph of §8 is superseded by §10; scale is accounted
for (§10); the birth and death of lonely components is derived (§11); §7 is updated.

v3 superseded v2 (retained). **Correction of direction (owner, chat 2026-12-12: "Have
you drifted back into classical proofs?"; reply accepted: "Yes, reorient").** v2's §6 went after
the slow window with a cap: a per-move growth factor multiplied over the number of setters. A cap
says the cascade cannot run far; it does not say what forces a handover or where the isolation goes.
v3 keeps §6's Lean results and data as records, withdraws the return lemma as the open item, and
adds the displacement map along paths (§8) and the cluster chain behind three of the long-word
triples (§9). §7 is rewritten. Third rung of the lower-orders programme. Order three is resolved with nothing owed
(`ORDER3_DISPLACEMENT_v3.md`), and order four is closed in the displacement frame
(`ORDER4_DISPLACEMENT_v4.md`). This note opens order five. It records:
- the AP's global instants (in Lean);
- the exact outcome map;
- the landing as the first lonely instant (in Lean, through an existence theorem);
- the word grammar that the existing word rules force;
- the near-AP account.

§6 is the cap on the landing (kept as a record); §7 lists what is open; §8 traces where the
landing's isolation comes from along paths; §9 explains three of the 13 long-word triples.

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
- Added in v3, exact, each with a `.out`:
  - `order5_long_word_trace_v1.py`: every move of the 13 triples (10 distinct words) whose word has
    length at least 7 in the grammar sample;
  - `order5_displacement_paths_v1.py`: lonely components along straight paths from three starts,
    334 targets (at most 8 per word, every word of the grammar sample), 1,002 paths;
  - `order5_cluster_chain_v1.py`: the chain conditions on the `dcbdcbd` triples, and witnesses of
    long words.
- Added in v4, exact, each with a `.out`:
  - `order5_global_starts_v1.py`: paths from the nearest primitive global-isolation start at
    scales `A = 1..4`, 334 targets, lonely set tracked on `[1, 4A]`;
  - `order5_global_survivors_v1.py`: the feature test on the targets with no survivor;
  - `order5_global_larger_scale_v1.py`: those targets at scales 6 to 9 (`.out`) and the last one at
    scales 11 to 13 (`_bc.out`).
- Added in v5, exact, each with a `.out`: `order5_word_intervals_v1.py` (§10 re-checked by words),
  `order5_word_bc_v1.py` (the `b = 5` target against 27,259 global starts), `order5_word_grid_construction_v1.py`
  (§13 on 1,685 subject cases), `order5_swallow_example_v1.py` and `order5_swallow_longwords_v1.py`
  (§14), `order5_word_chains_check_v1.py` (§15).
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

The slowest reading sets no move in either run, and no landing reaches `R = 4`. The longest word in
these samples has length 10. §9 gives exact witnesses of length 158 and 178; whether word length is
unbounded is a conjecture (§9). In the strict run,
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
move.** This holds on the samples (§2); in general it is open (§7, item 1). The Lean docstring of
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
stops. §9 explains the three `dcbdcbd` triples as bunched readings walking their lap windows; the
other long-word triples are not explained. ChainBounds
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

## 6. A cap on the landing (record; not the displacement mechanism)

**Status in v3.** This section bounds how far the cascade can run. It does not say what forces a
handover or where the isolation goes, so it is not the route to the slow window in this programme.
The Lean statements stay proved (standard axioms) and the data stay as records. The return lemma
below is withdrawn as the open item of order five; it is not pursued. The cap's tight case is a
cell boundary, not an AP instant: in the `dcb` cell with laps `(1, 1, 1)` the landing approaches
`27/8` `[P; approach T exact]` as the readings approach `(16/9, 8/3, 4)`, which is not the AP, and
`27/8` is not an AP instant.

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

> **Correction (v14, §25).** The window law below is false: exact counterexamples land at `310/91` and `620/181`, above `27/8`.
> The "0 violations" and the LP supremum `3.375` came from samples and sampled cells that missed `d ∈ (9, 248/27)`.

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

> **Return lemma (withdrawn as the open item in v3; not pursued).** If move `i` is set by a reading that has set before, then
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

Against the three steps of the programme (global isolations; reduction of arrangements to finitely
many cascade outcome types; the cascade locating each runner's isolation by type):
1. **Global isolations.** For the AP, `ap_global_five` `[L]`. For any integer speeds distinct mod 5,
   `[P]`: every reading `d` is nonzero mod 5, so for `u = 1..4` (5 prime) `d·u ≢ 0 mod 5` and `d·u/5`
   has fractional part in `{1/5, …, 4/5}`; the subject is lonely at `t = u/5`. Not in Lean.
2. **Finitely many outcome types.** Words are unbounded on the witnesses of §9 (conjecture: in
   general). §14 shows the 13 long-word triples of the samples are one mechanism, a run of swallowed
   components `[T exact on the 13]`; the unbounded witnesses of §9 are not checked by the rule.
3. **Where the isolation goes.** §13 `[P]`: every lonely word of every arrangement is the
   continuation, inside one word cone, of a φ(5) global instant of an explicit grid. So "the
   isolation is a displaced global isolation" is equivalent to "the subject is lonely". The
   content left is that the word cones cover every arrangement (§16).

Open items:
1. **Cone coverage (the existence statement).** Every reading vector lies in some word cone. In the
   owner's route (§17) this is the relay lemma along paths from a global grid. Proved
   here only where `d ≥ 4c`, and that proof uses native order four (§16, with a rule-3 flag). The
   slow window (`m_a = 0`, `R* < 4`) and §4's hypothesis on the slowest reading are its window form.
2. **Why a swallow run ends** (§14): each fast zone swallows at most one component, at strictly
   increasing laps; the runs end in every case seen, and why is not derived.
3. **Regions.** The order-four regions table has no order-five counterpart yet.
4. **Lean.** §5's near-AP chain, the component rule and the one-swallow lemma are `[P]`, not Lean.

Resolved in v5: the `b = 5` target of §10 (a choice-of-start effect, §13) and the ten long-word
triples left unexplained in §9 (the swallow mechanism, §14).

What carries upward: W1 and W2 are `[L]` for every `n ≥ 4`; §13 is stated for every order `n`, and
§12's derivation holds with 5 replaced by `n` (threshold `1/n`, bands `[m_j + 1/n, m_j + (n−1)/n]`) `[P]`.

## 8. Where the landing's isolation comes from: lonely components along paths `[T exact on samples; P at the AP]`

**Objects.** In the window `R ∈ [1, 4]` the slowest reading is clear, so the subject is lonely at
`R` exactly when `R` lies in no in-way window `((5k−1)/x, (5k+1)/x)` of `x ∈ {b, c, d}`, `k ≥ 1`. The
lonely set there is a finite union of closed components. Each component's left end is `1` or an
exit `(5k+1)/x`; its right end is `4` or an entry `(5k−1)/y`. When the landing lies in `[1, 4]`, it is
the left end of the first component, since the landing is the first lonely instant (§3). That the
landing lies in `[1, 4]` is open in general (§7, item 1); it holds on every path below.

**At the AP the windows tile the window `[P]`.** With readings `1, 2, 3, 4`, the windows meeting
`[1, 4]` are `(1, 3/2)`, `(4/3, 2)`, `(2, 3)`, `(9/4, 11/4)`, `(3, 11/3)`, `(7/2, 4)`. Their union is
`(1, 2) ∪ (2, 3) ∪ (3, 4)`, so the lonely set in `[1, 4]` is the four points `R = 1, 2, 3, 4`. These
are the `φ(5)` instants, each a point where an exit meets an entry.

**Displacement moves the windows.** Each window of `x` scales with `1/x`. Off the AP a meeting point
either opens into a component or is covered. Elsewhere a component can be born: an exit that was
covered separates from the next entry. A component can also die: an entry overtakes an exit.

**The check** (`order5_displacement_paths_v1.py`). Readings move on a straight line from a start
`P0` to the target. Every endpoint is `m/(x0 + λ·dx)`, so two endpoints meet at one exact rational
`λ`. Between such events the components and their endpoint labels are fixed. Components on
adjacent segments are linked when their closures meet at the event. Each component carries its
origin: the start components it continues, or its birth event. On all 1,002 paths the first
component's left end at `λ = 1` equals the cascade's landing.

| start `P0` | landing continues a start component | landing born on the path |
|---|---|---|
| end AP `(2, 3, 4)`, lonely points `1, 2, 3, 4` | 65 (`u = 1`: 3, `u = 2`: 15, `u = 3`: 36, `u = 4`: 11) | 269 |
| inner AP `(1, 2, 3)` | 29 | 305 |
| nearest integer readings (Python `round`, at least 1) | 287 | 47 |

On the end-AP paths, no AP instant survives anywhere in `[1, 4]` at the target on 260 of 334. Every
birth of a landing component is an exit separating from an entry of a different reading, or from
`R = 4`. No birth is at `R = 1`.

**Superseded in v4.** The "nearest integer readings" starts below were not, for the most part,
global isolations: only 31 of the 334 rounded starts have `0, 1, B, C, D` distinct mod 5
(`order5_global_survivors_v1.out`). §10
replaces this row with global-isolation starts.

**What this changes** (on these 334 sampled targets and these straight paths only). The picture "the
AP's isolation is pushed to the landing" holds for 65 of 334 targets from the end AP. On the other
269 the subject's isolation at the target sits in a component that did not exist at the AP: it was
created on the way, at a separation of two windows. From the nearest integer readings the landing
continues a start component on 287 of 334. Conjecture: this is the grid taking care of scale; the
start is an integer-speed arrangement, where the lonely set is computed exactly, and the
displacement from it is short. Other paths and other starts are not checked.

**The 47 grid exceptions (rule 10).**
- (i) Feature: not found. Every exception has some reading at distance at least `0.2` from its
  integer, but so do 263 of the 287 continuations, so distance is a correlate, not a distinguishing
  feature. By the largest distance of a reading from its integer, the counts (continues, born) are: below `0.1`:
  (6, 0); `[0.1, 0.2)`: (18, 0); `[0.2, 0.3)`: (46, 4); `[0.3, 0.4)`: (75, 7); `[0.4, 0.5)`:
  (119, 29); `[0.5, 0.6)`: (23, 7). Being a multiple of 5 does not separate them (29 of 47 exceptions
  and 147 of 287 continuations have a rounded reading divisible by 5).
- (ii) Forcing: the landing's component is born at the event printed in the `.out` (an exit of one
  reading separating from an entry of another).
- (iii) Mechanism: the same birth mechanism as on the AP paths.
- Unresolved: the distinguishing feature, and why the start component dies on these paths.

## 9. Three of the long-word triples are a cluster walking its lap windows `[P; T exact]`

Scope: the grammar sample has 13 triples with words of length at least 7 (10 distinct words,
`order5_long_word_trace_v1.out`). This section explains the three `dcbdcbd` triples. Of the other ten
`[OBS from the traces]`:
- nine have `d/c` between about 1.81 and 1.92, and in their traces `d`'s laps run at about twice the
  laps of `b` and `c`;
- one, `dbcdbcd` (`d/c` ≈ 1.120, `d/b` ≈ 1.289, laps 5, 4, 5, 6, 5, 6, 7), is bunched and repeats
  in the order `dbc`, which the `dcb` conditions below do not cover.

None of the ten is explained.

**The three `dcbdcbd` triples** (`order5_long_word_trace_v1.out`). Readings `b, c, d` lie between
about 16.9 and 19.9, within a ratio `d/b` below `1.17`, far from the nearest reading `1`. The cascade
walks the lap-4 windows of `d`, `c`, `b`, then the lap-5 windows, and lands at `d`'s lap-6 exit.

**The conditions `[P]`.** At lap `k` the windows of `d`, `c`, `b` start in that order.
- `d` hands to `c` and `c` hands to `b` inside lap `k` when `d/c` and `c/b` are below
  `(5k+1)/(5k−1)`.
- `b` hands to `d` at lap `k+1` when `d/b > (5k+4)/(5k+1)`.
- The chain ends at `d`'s exit at lap `K` when `c`'s and `b`'s lap-`K` windows start at or after it:
  `d/c ≥ (5K+1)/(5K−1)` and `d/b ≥ (5K+1)/(5K−1)`.

`[T exact]` All three triples satisfy these at laps 4 and 5 and end at lap 6
(`order5_cluster_chain_v1.out`).

**Distinguishing feature, forcing, mechanism (rule 10), for the three `dcbdcbd` triples.** (i) Three
readings bunched by ratios close to 1, at a large size relative to `d_min`, with the starting lap in
the band of laps where the conditions hold. (ii) The lap-by-lap overlap conditions above. (iii) One
mechanism, the handover within a lap and from lap to lap, repeated.

**Long words `[T exact witnesses]`.** With `c = bq`, `d = bq²`, the `dcb` conditions hold at the
laps `k` with `q < (5k+1)/(5k−1)` and `q² > (5k+4)/(5k+1)`: a band of laps, printed per row in
`order5_cluster_chain_v1.out`. Both bounds tend to 1 as the lap grows, so a `q` closer to 1 has a
band at larger laps, and a wider one.

| `b` | `q` | word | length | laps | landing `R*` |
|---|---|---|---|---|---|
| 97 | 2031/2000 | `(dcb)^7 d` | 22 | 20 to 27 | ≈ 1.3596 |
| 197 | 2031/2000 | `(cdb)^6 cd` | 20 | 40 to 47 | ≈ 1.1617 |
| 397 | 2031/2000 | `dcb` | 3 | 82 to 80 | ≈ 1.0101 |
| 797 | 2031/2000 | `c` | 1 | 162 | ≈ 1.0020 |
| 997 | 20031/20000 | `(dcb)^59 d` | 178 | 200 to 259 | ≈ 1.2959 |
| 1997 | 20031/20000 | `(cdb)^52 cd` | 158 | 400 to 453 | ≈ 1.1312 |
| 3997 | 20031/20000 | `dcb` | 3 | 802 to 800 | ≈ 1.0010 |

The band is laps 20 to 26 for `q = 2031/2000` and laps 194 to 258 for `q = 20031/20000`. The two
`dcb` chains (`b = 97`, `b = 997`) start inside their band and end one lap past it (laps 20 to 27, and 200 to 259). The short rows
(`b = 397`, `797`, `3997`) start at laps far outside the band, and the chain does not form. The two
`cdb` chains (`b = 197`, `b = 1997`) also start outside the `dcb` band yet run long; the `cdb` order
has its own conditions, which are not derived. Each landing equals the brute-force first lonely
instant, and the long words land early.

Conjecture: word length at order five is unbounded. The witnesses reach 178; no proof is given that
every length occurs. If it holds, a finite classification has to treat the chain as one type, with
its lap as a parameter.

## 10. Displacement from the nearest φ(5) global isolation `[T exact on samples; P for the coordinates]`

**Scale is already removed `[P]`.** Readings are speed differences in units of the nearest gap, and
`R = 5·d_min·t`. Speeds `g·(s + v_i)` for any `g > 0` and any common offset give the same readings
and the same lonely set in `R`. So `1, …, 5`, `0.00001, …, 0.00005` and `10⁶, …, 5·10⁶` are the one
reading vector `(1, 2, 3, 4)`, and the 334 targets are distinct up to scale. A start with a common
factor is the start at a smaller scale; every start below is primitive.

**The starts.** A global isolation at order five: integer speeds distinct mod 5. Then at every
`t = u/5` (`u` a unit mod 5, plus whole laps) every pair is at distance at least `1/5`. With the
subject at one end and speeds `s, s+A, s+B, s+C, s+D` (`A` the nearest gap), the condition is that
`0, A, B, C, D` are distinct mod 5, and in the subject's units the start readings are
`(1, B/A, C/A, D/A)` with global instants `R = A·u`. The AP is the start `A = 1`, `(B, C, D) = (2, 3, 4)`.
For each target and each scale `A`, the start is the primitive global isolation nearest in max-norm
on the readings. The lonely set is tracked on `[1, 4A]`, which holds `R = A·u` for `u = 1..4`.
Only the end-subject representation is used.

**Results** (`order5_global_starts_v1.out`; 334 targets; 0 mismatches between the first component and
the cascade landing):

| scale `A` | a global instant's component survives to the target | landing continues a global instant |
|---|---|---|
| 1 | 232 | 72 |
| 2 | 195 | 23 |
| 3 | 201 | 20 |
| 4 | 204 | 0 |
| some `A ≤ 4` | 326 | 96 |

A component survives when some descendant of it (through splits and merges) is present at the
target. Where the landing does not continue a global instant, it continues an earlier lonely
component of the start (one with no global instant), or is born on the path.

**The 8 targets with no survivor at `A ≤ 4` (rule 10).**
- (i) Feature: in all 8, `b` lies within `1/5` of a positive multiple of 5, so `b` is in the way at
  `R = 1` and the word starts with `b`. Not sufficient: 11 other targets with `b` within `1/5`
  of a multiple of 5 keep a survivor (`order5_global_survivors_v1.out`).
- (ii) What the feature forces `[P]`: a start at scale `A` has `B ≢ 0 mod 5`, so
  `|B − 5mA| ≥ 1` and `|B/A − b| ≥ 1/A − |b − 5m|`. The nearest start is far from the target in `b`
  when `b` is near `5m` and `A` is small.
- (iii) At scales 6 to 9 (`order5_global_larger_scale_v1.out`), 7 of the 8 keep a survivor at some
  scale. This recovers them; it does not explain them, and whether the same mechanism applies to
  them is not established.
- Unresolved: what separates the 8 from the 11 that survive at `A ≤ 4` with the same feature, and
  (iii) for the 7 recovered at scales 6 to 9.
- **Not understood:** the target `b = 5`, `c = 1088/91`, `d = 106282/4277` (word `bc`, landing
  `R* ≈ 1.3382`) keeps no survivor at any scale tried (1 to 4, 6 to 9, 11 to 13). Having two of
  `b, c, d` within `1/5` of a multiple of 5 does not separate it: of the 4 targets with that
  property (`order5_global_survivors_v1.out`), 2 survive at `A ≤ 4` and one more at `A = 6`. Other paths,
  other starts than the nearest, and the inner-subject representation are not tried.

**What this says about the frame** (these 334 targets, straight paths, nearest starts, `A ≤ 9`).
From the nearest global isolation, the subject's isolation at a global instant is preserved through
the displacement on 333 of 334 targets: some descendant of its component is present at the target. The cascade's
landing, the first lonely instant, is often a different and earlier component. The first is the
existence statement in the owner's frame; the second is the cascade locating the first isolation.

## 11. Births and deaths of lonely components `[P, from the definitions]`

In `[1, 4]` (and on `[1, 4A]` with the nearest reading's windows included), every lonely component
runs from an opening to an entry: its left end is an exit `(5k+1)/x` (`R = 1` is the nearest
reading's exit at lap 0) and its right end is an entry `(5k'−1)/y` (`R = 4` is the nearest reading's
entry at lap 1).
- At `R = (5k+1)/x`, a reading `y` is in the way exactly when `y/x` lies in
  `((5k'−1)/(5k+1), (5k'+1)/(5k+1))` for some `k'`.
- **Birth.** The component `[(5k+1)/x, (5k'−1)/y]` appears when `y/x` falls through `(5k'−1)/(5k+1)`
  while every other reading is clear of that point: `y` leaves the way at `x`'s opening, and the
  opening becomes lonely.
- **Death.** A component vanishes only when its two ends meet: some reading's entry reaches `x`'s
  opening, so that reading enters the way at the opening. (v4 said here that a window entering the
  middle splits a component. That is false: a component is one lap word's interval and never splits
  or merges (§12). The path tracker recorded no merge in any of its 8,862 listed components.)
- So, as the speeds vary, the handover is forced by a reading entering the way at the opening that
  holds the isolation. If another lonely opening exists, the isolation is there; that one exists is
  not derived (§7, item 3). This is the cascade's own
  in-way test at an opening, read in the speeds instead of in `R`.

Every birth and death on the tracked paths has this form by construction (events are endpoint
meetings). Which openings remain lonely after a death is not derived (§7, item 3).

## 12. Lap words and word cones `[P]`

(From the external notes "Lap words…" and "General lap-word geometry…", re-derived.) For the subject
with readings `d_j > 0` and time `t`, the lap word is `m_j = ⌊d_j t⌋`. The subject is lonely at `t`
exactly when every `d_j t` lies in `[m_j + 1/5, m_j + 4/5]`. So for a fixed word the clear times are
one interval
`C_m = [max_j (5m_j+1)/(5d_j), min_j (5m_j+4)/(5d_j)]`,
nonempty exactly when `(5m_i+1)·d_j ≤ (5m_j+4)·d_i` for all `i, j`. These inequalities are linear and
homogeneous in the readings, so the readings admitting word `m` form a convex polyhedral cone, the
**word cone** of `m`. Consequences:
- Along any straight path in the speeds that keeps the speed order, the parameters where a word is
  lonely form one interval.
- The lonely set is the disjoint union of the nonempty `C_m`. Distinct words have disjoint closed
  intervals, so each lonely component is exactly one word's interval: components are born and die,
  and never split or merge.
- §11's births and deaths are a cone's facets: `i`'s exit meets `j`'s entry,
  `(5m_i+1)·d_j = (5m_j+4)·d_i`.

`[T exact]` Re-check of §10 by words (`order5_word_intervals_v1.out`): wherever the global word's
target interval lies in the tracked window `[1, 4A]`, "a component survives" and "the word is
feasible at the target" agree on every case. The tracker missed survivors only where the word's
interval leaves the window. Counting by words, 327 of 334 targets keep a global word at some
`A ≤ 4` (the tracker found 326).

## 13. Every isolation is a displaced global isolation `[P, any order n; T exact at n = 5]`

**Proposition.** Take any arrangement of positive distinct speeds, a subject, and a word `m` that is
lonely for it. Put `D_j = n·m_j + r_j` with `r_j ∈ {1, …, n−1}` chosen so that the signed residues
`σ_j r_j` (`σ_j` the side of runner `j`) are distinct mod `n` and `D_j` increases with `d_j` on each
side. The integer arrangement `G`: subject `S0`, runner `j` at `S0 + σ_j D_j` (`S0` large enough for
positive speeds), has the same speed order and speeds distinct mod `n`, so it is a φ(n) global
isolation at `t = u/n`. At `t = 1/n` the subject's word at `G` is `⌊D_j/n⌋ = m_j`. Both ends lie in
the word cone of `m`, so `m` stays lonely along the straight speed path from `G` to the arrangement.

*Why the residues can be chosen.* Each block `[n m_j + 1, n m_j + n − 1]` contains every nonzero
residue; assign the `n − 1` target residues as a permutation and, within a side and block, order them
by reading. `[T exact]` `order5_word_grid_construction_v1.out`: for every subject of the 334 targets
(as end-subject arrangements) and of three of the external notes' arrangements, 1,685 cases, using the
cascade's first lonely word, the construction gives residues distinct mod 5, the same speed order,
positive speeds, the grid word equal to `m` at `t = 1/5`, and `m` feasible at `λ = 0, 1/2, 1`.

**Consequence.** The construction starts from the target's lonely word, so as a proof of existence it
is circular: it shows only that every isolation that exists lies in the cone of some global grid.
(v5 drew from this that the displacement frame "does not reduce existence". That conclusion is
withdrawn: it holds for this construction, not for the route of §17, which starts at the global
isolation and carries it forward without using the target's word.) Fixing the grid in advance, such as the nearest one, can fail
where a different grid succeeds. `[T exact]` For the `b = 5` target of §10, 520 global-instant words of
primitive starts at scales up to 40 within reading distance `1/2` are feasible at the target
(`order5_word_bc_v1.out`). That target is resolved: it was an effect of choosing the nearest start.
The external notes' multi-word relays (§15) are the same effect, for a fixed grid.

## 14. The component rule; all 13 long-word triples are swallow runs `[P; T exact]`

(From the external note "Order-five window reduction proof", re-derived.) In `R`, let `K` be the set
where readings `1, b, c` are clear; it is a finite union of closed components in each gate
`[5k+1, 5k+4]`.
- **Component rule.** For a component `W = [L, U]`: if `d` is clear at `L`, `L` is the first lonely
  point of `W`; otherwise let `E` be the exit of `d`'s zone containing `L`. If `E ≤ U`, `E` is the first
  lonely point of `W`. If `E > U`, no point of `W` is lonely (`W` is swallowed).
- **One swallow per zone.** One open `d`-zone (width `2/d`) contains at most one component of `K`:
  between two components lies a whole zone of a reading `x ≤ d`, of width `2/x ≥ 2/d`, which cannot fit
  inside a `d`-zone together with points of both. So swallowed components use strictly increasing
  `d`-laps.

`[T exact]` The external note's example, readings `(1, 58, 60, 118)`: 12 components swallowed at
`d`-laps 24 to 35, then exposed at `R = 91/60`, the cascade's 25-move landing
(`order5_swallow_example_v1.out`). `[T exact]` All 13 long-word triples of §9
(`order5_swallow_longwords_v1.out`): the rule's first exposed point equals the cascade landing in
all 13. The three `dcbdcbd` triples and `dbcdbcd` have 2 components swallowed, and the nine with
`d/c` near 1.8 to 1.9 have 2 to 4. In every case the laps are consecutive. The ten triples left
unexplained in §9 are this mechanism; the cluster chain of §9 is the same mechanism read through the
cascade. Why each run ends is open (§7, item 2).

## 15. The external relay examples `[T exact]`

`order5_word_chains_check_v1.out` reproduces exactly the external note's two chains along straight
speed paths to a fixed grid: subject 4 on `(1,2,3,6,11) → (1,3,4,5,12)`, words lonely on
`[0, 7/10]`, `[1/2, 5/7]`, `[5/7, 1]`; and subject 3 on `(11/10, 49/10, 47/5, 97/10, 57/5) → (1,5,8,9,12)`,
four words on `[0, 127/737]`, `[11/181, 37/71]`, `[1/3, 427/437]`, `[187/197, 1]`. With the grid fixed,
isolation passes through several words. With the grid chosen from the word (§13), one word
suffices, but that choice needs the word to exist. The notes' other counts (35 subject paths,
24 direct / 11 indirect, the 1,284-target stress test, the mirror rule holding in 3 of 12) are
theirs and are not re-checked here.

## 16. Why a lonely opening remains: where it stands

- **Reformulation `[P]`.** The subject is lonely exactly when its reading vector lies in some word
  cone (§12). Fix a time bound `T`. Along a straight path only finitely many words have a clear time
  `t ≤ T` (each `m_j ≤ d_j t` is bounded), so the parameters with a lonely time `t ≤ T` form a finite
  union of closed intervals. That set can end only where some word's interval ends: at a facet of
  its cone, where `i`'s exit meets `j`'s entry (or where its clear interval passes `T`). With a time
  bound, "why one remains" is: at each such end another word with a clear time `≤ T` is lonely.
  Without a time bound this reduction is not established: word intervals at ever larger times could
  accumulate. The window form takes `T` at `R = 4` and words with `m_a = 0`.
- **The fast-reading region `[P, using native order four]`.** If `d ≥ 4c`, the subject is lonely.
  Proof: order four gives `R₀` with readings `1, b, c` at fractional distance at least `1/4` from
  the integers in `x R₀/5`. Then every `R` with `|R − R₀| ≤ 1/(4c)` is clear for all three: for each
  `x ≤ c`, the shift `1/(4c) ≤ 1/(4x)` moves `x R/5` by at most `1/20 = 1/4 − 1/5`. So the component `W` of `K` through
  `R₀` has length at least `1/(2c)`. A `d`-zone has length `2/d ≤ 1/(2c)`, so `W` is not swallowed, and
  the component rule gives a lonely point. **Rule-3 flag:** this uses a theorem for fewer runners as
  a proof step. The order-eight analogue (order seven for the six slower readings, when the fastest
  reading is at least 7 times the next) would be excluded by RULES v6 rule 3. **Owner, 2026-12-12:**
  "we could use it but if we derived its own then that may lead to something else". So the result
  stands conditional on order four, and a derivation of the `d ≥ 4c` case inside order five's own
  mechanism is owed.
- **Open:** cone coverage where `d < 4c`, and why every swallow run ends (§14).

## 17. The route from a global isolation, and the lemma it needs `[P; T exact]`

**The route (owner, 2026-12-12).** Start at a φ(5) global isolation: integer speeds distinct mod 5,
lonely at `t = u/5` (`[P]`, §7 item 1; `[L]` only for the AP, `ap_global_five`). Move the speeds along a path to the target arrangement. If the subject's
isolation is carried at every point of the path, the target is lonely, and existence along the path
is inherited from the global start, not assumed. Nothing about the target's word is used.

**What carrying means `[P]`.** Fix a time bound `HI` (here `R ≤ 4A`, the window of the global instants
`R = A u`). Along a straight path only finitely many lap words have a clear time `R ≤ HI` (§12, §16),
each on one closed λ-interval. Call λ reached if a chain of such words, starting with a global word
feasible at λ = 0, with consecutive λ-intervals meeting, covers `[0, λ]`. The reached set is `[0, r]`
for some `r`, and the target is lonely by `HI` when `r = 1`. So the route needs one statement:

> **Relay lemma (owed).** At the right end `r < 1` of every reached set, some word lonely at `r` with
> `R ≤ HI` stays lonely beyond `r`.

At `r` the current word either reaches its time bound or dies at a facet, where its lonely interval
has shrunk to one instant with two readings on the edges (`i`'s exit meeting `j`'s entry, §12).

**Test `[T exact]`** (`order5_relay_cover_v1.out`, `order5_relay_detail_v1.out`; the 334 targets, the
nearest primitive global start at each `A = 1..4`, end subject, straight paths, `R ≤ 4A`):
- Every one of the 1,336 paths is reached, with at most 3 words. The `b = 5` target of §10, which
  had no single surviving global word from these starts, is reached at every `A` with 2 words.
- At `A = 1`, 102 paths need more than one word. Any relay word holds the isolation at a different
  instant from the dying one `[P]`: distinct words have disjoint lonely intervals (§12), so the
  hand-over is never local in time. For the relay word the script chooses (the one reaching furthest
  along the path; λ-ends exact): in 27 it was already lonely at λ = 0, at a lonely instant of the grid
  that is not one of its global instants; in 74 it is born on the path before the death point; in 1
  exactly at it.
- In 4 of the 102 the dying word's last instant is `R = 4`, equal to the time bound. These are facet
  deaths like the rest, not bound effects: the word has `m_a = 0`, so its interval ends at reading 1's
  entry `R = 4` whatever the bound, and raising the bound to `R ≤ 8` and `R ≤ 20` leaves the word's
  λ-interval unchanged (`order5_relay_timebound_v1.out`, `[T exact]`). (i) the death is at reading 1's
  entry; (ii) another reading's exit reaches `R = 4`; (iii) same mechanism as the other deaths.
- The 27 relay words lonely from λ = 0: (i) they sit at a non-global lonely instant of the grid;
  (ii) what keeps them lonely along the whole path is not understood; (iii) whether this is the same
  mechanism as carrying a global word is not understood.

**Where the isolation goes, as observed.** When a word dies, the isolation is already held at another
instant (`[P]`, by disjointness), by a word born earlier on the path or carried from the grid
(`[T exact]` on the 102). The hand-over is along the path, not in time. Whether a second word is alive at every death, on every path, is the relay lemma; it is owed, and on the 1,336 paths it held.

**Status.** If the relay lemma holds on a path from a global grid, the target at its end is lonely
(by time `HI`). The relay lemma on a path implies existence at every arrangement on the path, so the
relay lemma at a death point carries the content of existence there; what it adds is the structure
available at that point (a tight lonely instant, a path from a global grid, and the earlier words of
the chain). The external notes' three- and four-word chains (§15) are relays of this kind.

## 18. Attacking the relay lemma: robustness (W) and closedness (C)

Throughout: one subject, readings `d_j > 0`, a lonely instant `t` means every `d_j t` has fractional
part in `[1/5, 4/5]`. Speeds move along a straight (affine) order-preserving path, so each reading
is affine in λ and the log-rates `ρ_j = d_j'/d_j` at a point can be any vector (four other runners
move freely).

**18.1 Interior points `[P]`.** If some lonely instant lies strictly inside its component, every
reading has slack there, so that instant stays lonely under every small change of the speeds.

**18.2 The wall criterion `[P, any order n]`.** Let `t*` be a singleton (a lonely component that is a
single instant), with lower pinners `L` (fraction `1/5`) and upper pinners `U` (fraction `4/5`); the
others have slack. Its word stays lonely for small `λ > 0` iff `ρ_i ≥ ρ_j` for every `i ∈ L`, `j ∈ U`.
*Proof.* The word needs `(m_i + 1/5)/d_i ≤ (m_j + 4/5)/d_j` for `i ∈ L`, `j ∈ U`, with equality at
`λ = 0`. Cross-multiplied, `(m_j+4/5) d_i − (m_i+1/5) d_j` is affine in `λ`, zero at 0, with
derivative a positive multiple of `ρ_i − ρ_j`. (The external note "Terminal walls…" gives the same
test as signs of `F'_ij`; the log-rate form is ours.) So a wall (an arrangement whose every lonely
instant is a singleton) keeps its isolation in every direction **if**, for each of the 24 strict
orders of the readings, some singleton has all of `L` ranked above all of `U`. (Sufficient only. The
converse is not proved: after a change the readings need not stay commensurable, and lonely
instants far from the wall's singletons are not excluded.)

**18.3 Mirror pairing `[P]`.** If the readings are commensurable, `d_j = h K_j` with integers `K_j`,
then `t ↦ 1/h − t` maps the lonely set to itself and sends fraction `1/5` to `4/5`: each singleton
`(L, U)` has a mirror singleton `(U, L)`. If a singleton has one lower and one upper pinner, `(i, j)`,
its mirror is `(j, i)`, and for any `ρ` one of `ρ_i ≥ ρ_j`, `ρ_j ≥ ρ_i` holds. So **a commensurable
wall whose singletons each have one lower and one upper pinner keeps isolation in every
direction.** At a complete-residue grid the mirror of the class `u/5` is the class `(5−u)/5`: this is
the external note's case (B) (residue-1 and residue-4 pinners swap sides between `1/5` and `4/5`),
which re-derives as stated. Its case (A) (a missing absolute residue `r`: at the class `u` with
`ur ≡ 4`, no reading is at `4/5`, so a slightly later instant is interior) also re-derives `[P]`.

**18.4 Audit of commensurable readings `[T exact]`** (`order5_integer_walls_v1.out`,
`order5_integer_walls_v1_n60.out`; the two walls, their instants and pinners are listed in
`order5_integer_walls_list_v1.out`). Every multiset `1 ≤ K_1 ≤ … ≤ K_4 ≤ 60` with gcd 1 (544,973
vectors; one period holds every lonely instant): none has an empty lonely set; 544,971 have an
interior lonely instant; exactly two are walls, `(1,2,3,4)` and `(1,3,4,7)`. Their lonely sets are the
four instants `u/5` and nothing else, each a single-pair singleton; the mirror pairs them; both keep
isolation in every direction. Both are complete-residue grids (end-subject readings of speeds
distinct mod 5). The same two patterns are the external note's six of seven all-touch walls (their
count, not re-checked). **Flag:** `(1,2,3,4)` and `(1,3,4,7)` may be the "tight instances" for four
speeds named in the literature; that is not used here, and the citation is not checked.

So, among commensurable readings up to 60, isolation is tight only at the φ(5) global isolations
themselves, and there the pairing of `u` with `5 − u` carries it in every direction.

*The two walls, rule 10* (`order5_caseB_walls_v1.out`). (i) Feature: every unit residue mod 5 occurs
once among the readings (case B of §19.1). For readings of a grid (no reading `≡ 0`) that is
necessary `[P]`: in case A a slightly later instant than a global class is interior. Over all integer
vectors up to 60 it holds of both walls `[T exact]`. It is not sufficient: of the 19,191 case-B vectors up to 60,
19,189 have an interior lonely instant `[T exact]`. (ii) What forces these two to have no interior
instant: not understood. (iii) Same mechanism for both: each is lonely exactly at `u/5`, single-pair,
mirror-paired `[T exact]`; whether one reason excludes interior instants for both is not understood.

*The external notes' seventh wall* `(24/5, 2, 6/5, 16/5) = (2/5)·(12, 5, 3, 8)`. (i) Its readings mod 5
are not a complete residue set (residues 3, 0, 3, 2). (ii) It is a wall only within `t ≤ 1`: over a
full period it has interior lonely instants, `t ∈ [11/10, 19/16]` and `[21/16, 7/5]` `[T exact]`.
(iii) A time-window effect, not a wall; outside the two-wall mechanism.

**18.5 Incommensurable readings.** Not covered by 18.3 or 18.4. Whether an incommensurable reading
vector can be a wall is open.

**18.6 What the relay lemma is now `[P]`.** Write S for the set of λ in `[0, 1]` at which the subject is
lonely (at any time). λ = 0 is in S (global grid). Two statements:
- **(W) robustness:** every lonely arrangement stays lonely under all small changes of the speeds.
  Proved for 18.1 and 18.3; `[T exact]` for every commensurable vector up to 60; open for walls among
  incommensurable vectors and commensurable vectors beyond 60 with a multi-pinner singleton.
- **(C) closedness:** a limit of lonely arrangements along the path is lonely.
(W) makes S open in `[0, 1]`, (C) makes it closed, so together S = `[0, 1]`: the target is lonely,
carried from the global grid. (W) is local and contains no existence content. (C) is where the
existence content sits: if λ_k → r with λ_k lonely and r not lonely, the lonely instants of λ_k must
run off to infinity. They cannot stay bounded: finitely many words have instants below a bound, one
of them is lonely for infinitely many λ_k, and its λ-set is closed. So (C) is equivalent to "lonely
instants do not escape to infinity at a limit". A uniform bound on the first lonely instant of every
lonely arrangement (for example the slow window, landing `R ≤ 4`, open item 1) would give (C).

**Status.** The relay lemma reduces to (W), local and proved except on two named classes, and (C),
a non-escape statement that carries existence. Neither is fully proved.

**Other orders `[P]`.** 18.3's argument holds at any order `n` for commensurable readings: `t ↦ 1/h − t`
sends fraction `1/n` to `(n−1)/n`, and at a grid with speeds distinct mod `n` it pairs the class `u/n`
with `(n−u)/n`. At order eight that is the pairing of the four odd classes `u ↔ 8 − u`. Whether walls
at order eight are again only global isolations is not tested.

## 19. Three further external notes; the closedness part against the framework

**19.1 Unit-residue local theorem `[P, any order n; T exact at n = 5, 8]`.** (External note "Phi-n
unit-residue local bridge", re-derived.) At a grid with speeds distinct mod `n`, a subject's
readings `K_j` have signed residues running through every nonzero class once; taking absolute
values keeps each residue's gcd with `n`, so exactly φ(n) readings are units. At a class `u/n`
(`u` a unit) a reading is a lower pinner iff `K u ≡ 1` and an upper pinner iff `K u ≡ −1`; nonunit
readings are never pinners.
- Case A: some unit residue `r` is absent. At `u ≡ −r⁻¹` no reading is an upper pinner, and at
  `u/n + 1/(2n²·K_max)` every reading is strictly inside its band.
- Case B: every unit residue once. At `1/n` the residue-1 reading `i` is the only lower pinner and the
  residue-`(n−1)` reading `j` the only upper pinner; at `(n−1)/n` they swap (§18.3's mirror pairing).
*Neighbourhood.* Case A: the instant `t*` has strict slack for every reading, and slack depends
continuously on the speeds, so `t*` stays lonely in a neighbourhood. Case B: for nearby readings
`d_i, d_j` take `T_i = K_i/(n d_i)` and `T_j = (n−1)K_j/(n d_j)`; reading `i` sits on its lower edge at
`T_i` and `j` on its lower edge at `T_j` (as `(n−1)K_j ≡ 1`). At `T_i`, reading `j` is clear iff
`K_i d_j ≤ K_j d_i`; at `T_j`, reading `i` is clear iff `K_j d_i ≤ K_i d_j`. One of the two holds. The
other readings have strict slack at `1/n` and `(n−1)/n` at the grid, and `T_i, T_j` move continuously,
so they stay clear in a neighbourhood. Finitely many readings and subjects give one neighbourhood
for all. (This step is the external note's; checked here.)
`[T exact]` `unit_residue_grid_check_v1.out` checks the case split at the grid instants (not under a
change of speeds): every grid with `q ≤ 16` (`n = 5`, 1,520 subject cases) and `q ≤ 14` (`n = 8`,
512 subject cases) is in case A or B as described, with no failure.
At order eight this gives an all-subject neighbourhood of every grid with speeds distinct mod 8,
from the four odd classes alone. It is stated in the framework's objects (φ(n) classes, pinners,
the `u ↔ n−u` pairing) and is a candidate for Lean.

**19.2 The torus notes ("Rational-path torus bridge…", "Boundary-skeleton bridge…").** Their
mechanism is that an irrational-slope flow on a 2-torus is dense and a rational slope `p/q`
passes within `1/(2q)` of every point. RULES v6 rule 7 allows density when the exact claim is proved
and shown to yield the needed step (correcting a first draft here that set it aside by name). On
substance: on a path with rational endpoints a rational target sits at a rational parameter (λ = 1
has denominator 1, as the notes say), and the parameters they leave unsettled are rationals with
small denominator, so every integer target stays unsettled. Their result (all but finitely many
parameters of a rational path from a grid are lonely) is not re-checked here. It does not reach an
integer target, which is where §18's walls live.

**19.3 Closedness (C) against the framework.** §18.6 framed the relay lemma as "S is open and
closed". That is a connectivity argument, and the remedy it suggested for (C) was a uniform bound on
the first lonely instant. Rule 7 allows both if proved; neither says what changes or where the
isolation goes (rule 8 prefers that). In the framework's own objects `[P, from §18.6]`: (C) can fail at `r` only if the cascade's landing
(the first lonely instant) runs to infinity as λ → `r`, so the lap words of the lonely components
grow without bound. At a rational `r`
that is the question of existence at one integer arrangement. (C) is not attacked here.

## 20. Lean at every order `n`: residue walls `[L]`

Module `LonelyRunner/LRC/Spec/UnitResidueWallsN.lean`, namespace `LRC.SpecN.UnitResidueWalls`,
nested repo commit `e57f3d22`. Built with `lake build LonelyRunner.LRC.Spec.UnitResidueWallsN`
(2,426 jobs, exit 0); `#print axioms` = `[propext, Classical.choice, Quot.sound]` for each of the six;
no `sorry`, no `native_decide`. Threshold `1/n`, any `n ≥ 2`, so each applies at order eight as stated.
- `clear_of_mod`, `mod_of_clear`: a reading whose position (reading times instant) is `z/(n b)`
  (integers, `b > 0`) is at circular distance at least `1/n` from the integers iff
  `b ≤ z mod (n b) ≤ (n − 1) b`. For reading `K` at instant `a/(n b)` the position is `K a/(n b)`.
- `grid_global`: integer speeds pairwise distinct mod `n`; every runner is lonely at `u/n` for every
  `u` coprime to `n`. This is §7 item 1's `[P]` for every grid, now `[L]`, at every order.
- `word_left_end`: a lonely instant moves left to its lap word's left end, which is lonely and is
  the lower-edge entry `(m_i + 1/n)/d_i` of some reading (real readings, any finite index set).
- `exists_lonely_iff_entry`: positive integer readings (any finite index set) have a lonely instant
  iff some reading `i` and lap `m ≥ 0` put every remainder `K_j (n m + 1) mod (n K_i)` in
  `[K_i, (n − 1) K_i]`. It is an equivalence: it restates existence at an integer arrangement as a
  finite residue condition on lower-edge entries, and does not prove that the condition holds.
- `post_class_entry`: after the class `u/n`, the instant `(u e + c)/(n e)` is clear for a reading `K`
  with class residue `r = u K mod n` when `e ≤ r e + c K − w n e ≤ (n − 1) e` for some lap shift `w`.
  With `c = 1`, `w = 0`, `e` the least zero-residue reading, this is the external note's zero-cluster
  first exit; with `c = 2`, `e` the unique upper pinner, it is the upper-pinner re-entry (the pinner
  itself uses `w = 1`).

**Checks of the two notes `[T exact]`** (`experiments/n8/lower/collision_wall_notes_check_v1.out`,
order eight): `(8,4,5,10,16,23,31)` is lonely at `41/64`; `(2,2,5,8,12,17,23)` is not lonely at `41/64`
(reading 17 at fraction `57/64`) and is lonely at `9/40`; `(1,2,3,4,5,7,8)` is lonely at none of
`(8m+1)/64` and is lonely at `9/56`; the path `(1,…,8) → (2,4,6,9,12,16,21,27)` passes the entry
criterion at all 648 subject cases of its 81 reduced parameters with `q ≤ 16`. The criterion agrees
with the exact lonely set on all 31,824 multisets of seven readings up to 12. Their classification
counts of the 648 walls (313 / 199 / 32 / 104) are theirs, not re-checked.

**Where this stands.** The entry criterion is the cascade's lower-edge entry read as a map of the
speeds: an isolation always begins at some reading's entry. The two post-class lemmas name two
ways the entry after a φ(n) class is forced. Neither covers every wall. The notes' near miss
`(2,2,5,8,12,17,23)`, rule 10: (i) at the class `5/8` the zero-cluster exit `41/64` fails because
reading 17 has class residue 5 and `17 > (7 − 5)·8 = 16` `[T exact]`; (ii) the lonely instant `9/40`
is reading 5's lap-1 entry, with every remainder in band `[T exact]`; what makes that reading and lap
the one is not understood; (iii) it is not a post-class entry, so it is outside both lemmas; whether
one mechanism covers it and the notes' 104 walls left by both lemmas (their count, not re-checked)
is not understood. Owed in Lean: the neighbourhood
statements (the wall criterion §18.2, the mirror pairing §18.3, the unit-residue theorem §19.1),
which need a continuity argument on real speeds. (v10: in Lean in §21, scope stated there.)

## 21. Lean at every order `n`: the neighbourhoods `[L]`

Module `LonelyRunner/LRC/Spec/UnitResidueNbhdN.lean`, namespace `LRC.SpecN.UnitResidueNbhd`, nested
repo commits `9ffe81d1`, `c41c7567`. Built with `lake build LonelyRunner.LRC.Spec.UnitResidueNbhdN`
(2,427 jobs, exit 0); `#print axioms` = `[propext, Classical.choice, Quot.sound]` for each result
below; no `sorry`, no `native_decide`. Threshold `1/n`; `n ≥ 3` for the unit-residue results, so each
applies at order eight as stated.

- `lonely_nbhd_of_strict` (§18.1): readings `d` on any finite index set; if every reading is strictly
  more than `1/n` from the integers at an instant `θ`, then for all readings near `d` every reading is
  at least `1/n` from the integers at the same `θ`.
- `word_feasible_iff`, `word_cone_convex` (§12): for positive readings, a lap word `m` has a clear
  instant iff `(m_i + 1/n) d_j ≤ (m_j + 1 − 1/n) d_i` for all `i, j`; the set of readings for which a
  word is feasible is convex.
- `word_survives_right` (§18.2): straight path `d(t) = a + t b` from positive `a`. If the word is
  feasible at `a` and every pair `(i, j)` is strict at `a` or has `(m_j + 1 − 1/n) b_i ≥ (m_i + 1/n) b_j`,
  the word stays feasible for all small `t ≥ 0`. At a singleton with lower pinner `i` and upper pinner
  `j` the pair is tight, `(m_j + 1 − 1/n) a_i = (m_i + 1/n) a_j`, and the slope condition is
  `b_i/a_i ≥ b_j/a_j`, the log-rate condition `ρ_i ≥ ρ_j` of §18.2. Sufficient only, as in §18.2.
- `mirror_clear`, `mirror_lower_upper` (§18.3): for an integer reading `K`, the position `K(1 − θ)` is
  as far from the integers as `Kθ`, and a lower-edge position `m + 1/n` at `θ` is an upper-edge
  position `(K − m − 1) + (1 − 1/n)` at `1 − θ`.
- `caseA_nbhd` (§19.1, case A): positive integer readings `K`, a class `u ≥ 0` with every residue
  `u K_j mod n` in `[1, n − 2]` (no reading at the upper residue `n − 1`), and `M ≥` every `K_j`. For all
  real readings near `K`, every reading is clear at the one instant `u/n + 1/(2 n² M)`.
- `caseB_nbhd` (§19.1, case B): positive integer readings with exactly one reading `a` at residue 1,
  one `b` at residue `n − 1`, all others in `[2, n − 2]`. For all real readings `d` near `K`: if
  `K_a d_b ≤ K_b d_a`, the subject is lonely at `a`'s entry `K_a/(n d_a)`; otherwise at `b`'s entry
  `(n − 1) K_b/(n d_b)`. These are the classes `1/n` and `(n − 1)/n`, the mirror pair of §18.3.
- `grid_nbhd`, `grid_nbhd_all`: integer speeds `v : Fin n → ℤ` pairwise distinct mod `n`. There is one
  neighbourhood of `v` in the real speeds `Fin n → ℝ` on which every runner is lonely at some
  instant `θ > 0`. Route: the subject's positive readings `|v_j − v_s|`. A positive reading at
  residue `±1` comes from a signed reading at residue `±1` (`abs_pm_one`); signed readings are
  distinct mod `n`, so at most two positive readings sit at `±1`. None at `n − 1`: case A with
  `u = 1`. None at `1`: case A with `u = n − 1`. One at each: case B.

**What changed from §19.1.** §19.1 splits on all unit residues of the positive readings: case A
when some unit residue `r` is absent (class `u ≡ −r⁻¹`), case B when every unit residue occurs once.
The Lean route splits on the residues `±1` only: case A when `n − 1` is absent (`u = 1`) or `1` is
absent (`u = n − 1`), case B when each occurs once. A grid whose positive readings have one reading at
each of `±1` but miss another unit residue is case A in §19.1 and case B in Lean; both give the
neighbourhood. The Lean route does not use §19.1's count of φ(n) unit readings.

**Where this stands.** In the route of §17, the start is a grid's global isolation (§20,
`grid_global`). `grid_nbhd_all` now gives an open set of real arrangements around every such grid on
which every runner is lonely, at every order including eight. This is part (W) of §18 at the start of
every path. What it does not give: the size of the neighbourhood (not quantified), robustness at
walls away from grids (§18.4, §18.5), and closedness (C). (C) is still existence at integer
arrangements along the path (§18.6, §19.3); `exists_lonely_iff_entry` (§20) restates it as a residue
test on lower-edge entries and does not prove it.

## 22. φ(8) classes read at a dyadic scale; two existence theorems for integer readings `[L]`

**22.1 Objects.** Integer readings `K_j ≠ 0` of one subject (any finite number; signs do not matter,
as the distance to the integers is symmetric). At scale `D = 2^k`, `M = 8D`, the instants `u/M` with
`u` odd are the four φ(8) classes `u₀/8` (`u₀ ∈ {1,3,5,7}`) read across the `D` laps: `u = u₀ + 8ℓ`.
Reading `K` is clear at `u/M` iff `D ≤ u K mod M ≤ 7D` (`Clr k K u`; §20's `clear_of_mod` turns this
into distance at least `1/8`). By 2-adic valuation `ν(K)`: valuations `k, k+1, k+2` are clear at every
odd `u` (E298's `clear_two_adic`, re-proved here as `clr_middle`); valuations `≥ k+3` are blocked at
every odd `u`; a valuation `s < k` is blocked at exactly a quarter of them `[P, external note; T exact
for K ≤ 599, k ≤ 5]`.

**22.2 Lean.** Module `LonelyRunner/LRC/Spec/DyadicScaleN.lean`, namespace `LRC.SpecN.DyadicScale`,
nested repo commit `81faa492`. `lake build LonelyRunner.LRC.Spec.DyadicScaleN` exit 0 (2,427 jobs);
`#print axioms` = `[propext, Classical.choice, Quot.sound]` for each of the nine results below; no
`sorry`, no `native_decide`. Threshold `1/8`.
- `card_blk_le`, `card_blocked_le`: a reading of valuation `≤ t`, `t < k`, is blocked at no more than
  `2^t` of the `2^(t+2)` numerators `u + ℓ·2^(k+1−t)` (`ℓ < 2^(t+2)`), for any starting `u`. Lean proves
  the upper bound only; the exact count (a quarter) is not formalised.
- `clr_shift`: a reading divisible by `2^(t+2)` sits at the same position at every `u + ℓ·2^(k+1−t)`.
- `lift_cluster`: a set `S` of readings with odd `u`; a cluster `G ⊆ S` of at most three readings of
  valuation `≤ t < k`; every other reading of `S` is either divisible by `2^(t+2)` and clear at `u`, or of
  valuation in `[k, k+2]`. Then some `u + ℓ·2^(k+1−t)` is clear for all of `S`.
- `four_high`: nonzero integer readings, every valuation `≤ k+2`, at most three of valuation `< k`. The
  readings are all at least `1/8` from the integers at some `θ > 0` (the statement gives `θ > 0`; the
  proof builds `θ` as an odd numerator over `2^(k+3)`). This is the note's
  "four-high-reading theorem" with seven readings (at least four in the top window `[k, k+2]`), and
  holds for any number of readings.
- `layered`: cuts `k = c₀ > c₁ > ⋯ > c_m = 0`, every valuation `≤ k+2`, at most three readings with
  valuation in `[c_{i+1}, c_i)` for each `i`, and for `i ≥ 1` no reading of valuation `c_i − 1`; readings
  nonzero. The readings are all at least `1/8` from the integers at some `θ > 0`. This is the note's "layered no-crossing corollary" (consecutive-
  valuation components of at most three readings, separated by at least one empty level): put a cut
  at the bottom of each component.

**22.3 In the framework's objects (rule 8).** What changes: the φ(8) class instant is moved by whole
lap shifts `2^(k+1−t)/2^(k+3) = 1/2^(t+2)` of the period. Readings divisible by `2^(t+2)` return to
the same position at each shift; a reading of valuation `s ≤ t` advances by an odd multiple of
`1/2^(t+2−s)` per shift, so it is in the way at a quarter of the shifts at most. Where the isolation
goes: to a shifted class instant at which no cluster reading is in the way, found one cluster at a
time from the top valuation down. What forces the handover: nothing is forced; these are existence
statements, not the cascade's landing. The cascade enters through two Lean results: the cascade
from the bound reaches a fixed point iff the subject is lonely (`doorArrives_iff`,
`LRC/Spec/Doors.lean`, [L]), and a fixed point reached from the bound is the first lonely instant
(`first_isolation_of_fixed`, `LRC/Cascade/Iteration.lean`, [L]). The external note's "conditional
first-event law" is these two together. Scope: readings of one subject at an integer
arrangement. The bridge to `LonelyRunnerAt8` on an integer arrangement (readings `v_j − v_s`) is direct
`[P]`, and rational arrangements reduce to integer ones by a common denominator `[P]`; neither bridge
is in Lean.

**22.4 Correction to §20 (the near miss).** §20 and E1051 amendment 1 asked why reading 5 at lap 1
gives `9/40` for `(2,2,5,8,12,17,23)`. That is a later lonely component, not the cascade's landing.
`[T exact]` (`dyadic_scale_notes_check_v1.out`): from the bound `1/16` only reading 17 is in the way
(position `1 + 1/16`); its next opening `9/136` clears all seven; the landing is `9/136`, the earliest
lonely lower-edge time, with interval `[9/136, 7/96]`. Rule 10: (i) one reading in the way at the bound;
(ii) its next opening clears the rest; (iii) the one-move mechanism. The `9/40` question is withdrawn as
a landing question.

**22.5 Checks of the five notes `[T exact]`** (`experiments/n8/lower/dyadic_scale_notes_check_v1.out`).
- Cascade chains from the bound, each landing equal to the earliest lonely lower-edge time:
  `(1,2,3,4,5,7,8)`: `1/8 → 9/64 → 9/56`, interval `[9/56, 7/40]`; `(1,6,14,15,4,8,16)`: eight changes to
  `33/112`, interval `[33/112, 39/128]`; `(16,32,49,66,84,103,123)`: five changes to `17/984`, interval
  `[17/984, 1/56]`.
- Scale examples reproduce (`5/16`, `3/16`, `11/64`, `35/256`); `(1,2,3,4,5,7,8)` has no clear odd
  numerator at `D = 2`.
- Scale-2 criterion (clear odd numerator over 16 iff no reading `≡ 0 mod 16` and the odd readings miss
  one of the signed classes `±1, ±3, ±5, ±7` mod 16): no disagreement on all 657,800 multisets of seven
  readings in `1..20`. `[P, external note]`; not in Lean.
- Blocker count (exact quarter for valuation `< k`; none for `[k, k+2]`; all for `≥ k+3`): 3,594 cases,
  no mismatch. Overlap `D/4` for valuations `s < t < k`, `t − s ≥ 2`: 5,124 pairs, no mismatch.
- `four_high` hypotheses: 1,369,519 applicable multisets in `1..24`, and 10,979 applicable among 20,000 random draws in
  `1..4096`,
  none without a clear odd numerator at scale `2^k` (the theorem is now [L]; this is a check of the
  script against it).
- Perfect quartet tilings (four low readings blocking every odd numerator exactly once), exhaustive
  with entries `< 8D`: `D = 4`: valuation shapes `(0,0,1,1)` 64, `(0,0,0,0)` 32, `(1,1,1,1)` 16;
  `D = 8`: `(0,0,0,0)` 64, `(1,1,2,2)` 64, `(1,1,1,1)` 32, `(2,2,2,2)` 16. Only the two shapes the note
  states occur. The shape lemma is `[P, external note]`, not in Lean.
- Not re-checked: the 104-wall counts and the 35,976-instance path audit (theirs).

**22.6 Outside both theorems: rule 10.** `[P]` (the hypotheses depend only on the valuations, and
`k = v − 2` is the least admissible `k`, a larger `k` only moving readings below the window): the
theorems fail to apply exactly when, at the top scale, a
consecutive-valuation component holds four or more readings below the window `[k, k+2]` (or a reading
has valuation `≥ k+3`, which the choice `k = v − 2` excludes). Three exact examples, all with a lonely
landing reached by the cascade:
- `(1,2,3,4,5,7,8)`: component `{0,0,0,0}` (readings 1,3,5,7) perfectly tiles the odd numerators at
  `D = 2`. (i) Feature: four odd readings in all four signed classes mod 16. (ii) Forced: reading 8 in
  the way at `1/8`, opens at `9/64`, where reading 7 is in the way and re-enters at `9/56`. (iii) The
  upper-pinner re-entry of §20 (`post_class_entry`, `c = 2`).
- `(1,6,14,15,4,8,16)`: mixed tiling `(0,1,1,0)` at `D = 4`. (i) Feature: four low readings in two
  adjacent levels. (ii) Forced: an eight-change chain with changing setters. (iii) Not understood: no
  named mechanism covers the chain.
- `(16,32,49,66,84,103,123)`: five low readings. (i) Feature: a component of five. (ii) Forced: a
  five-change chain, setters `123, 103, 84, 66, 123`. (iii) Not understood.

**Where this stands.** For integer readings, existence is now `[L]` on two valuation families: at most three readings below the top window, and separated clusters
of at most three. What remains for integer readings is the class with a consecutive-valuation
component of four or more low readings; the three examples above are lonely by their cascade chains,
with no general rule yet. Closedness (C) at a rational parameter on these families follows through
the two `[P]` bridges of §22.3 (readings to subject, rational to integer arrangement), not in Lean.

## 23. From readings to the subject, and from rational to integer arrangements `[L]`

Module `LonelyRunner/LRC/Spec/DyadicSubjectN.lean`, namespace `LRC.SpecN.DyadicSubject`, nested repo
commit `e62f44bc`. `lake build LonelyRunner.LRC.Spec.DyadicSubjectN` exit 0 (2,554 jobs);
`#print axioms` = `[propext, Classical.choice, Quot.sound]` for each of the eight results below; no
`sorry`, no `native_decide`. Objects are those of the target: `LonelyForSubject v k` (`Spec/Doors.lean`,
some `t > 0` at which every other runner is at least `1/8` from runner `k`) and `DoorArrives v k` (the
cascade from the bound reaches a fixed point).
- `lonelyForSubject_of_readings`: integer speeds `w : Fin 8 → ℤ`, subject `k`; if the readings
  `w i − w k` (`i ≠ k`) are all at least `1/8` from the integers at some `θ > 0`, then
  `LonelyForSubject w k`.
- `lonelyForSubject_of_scale`: real speeds with `v i = c · w i`, `c > 0`: `LonelyForSubject w k` gives
  `LonelyForSubject v k` (instant `θ / c`).
- `exists_int_scale`, `exists_int_scale_injective`: every rational arrangement `v : Fin 8 → ℚ` is
  `c · w` with `c > 0` and `w` integer (`c = 1/q`, `q` the product of the denominators); `w` is
  injective when `v` is.
- `four_high_subject`, `layered_subject`: an arrangement `v = c · w`, `c > 0`, `w : Fin 8 → ℤ` injective,
  subject `k`; the hypotheses of `four_high` (resp. `layered`) on the seven readings `w i − w k`. Then
  `LonelyForSubject v k`.
- `four_high_arrives`, `layered_arrives`: the same hypotheses give `DoorArrives v k` (through
  `doorArrives_iff`). That the fixed point reached is the first lonely instant follows from
  `first_isolation_of_fixed` `[P]`: the composition for an arrangement's difference set is not stated in
  this module.

**Scope.** Every arrangement whose speeds are a positive multiple of distinct integers (every rational
arrangement in particular), and every subject whose seven readings meet the valuation hypotheses of
§22.2. The hypotheses are on the readings `w i − w k` of the chosen `w`. Replacing `w` by `2w` adds one
to every valuation, so with `k` raised by one the hypotheses hold for `2w` iff they hold for `w` `[P]`;
an odd factor leaves the valuations unchanged `[P]`. Neither is in Lean. No
positivity or ordering of the speeds is used, so the statements hold for positive speeds as rule 1
requires. Arrangements with an irrational speed ratio are outside.

**Where this stands.** Closedness (C) at a rational parameter is now `[L]` for every subject whose
readings fall in the two valuation families: the arrangement at that parameter is `c · w` with `w`
integer, and the subject is lonely there. What remains for rational arrangements is the class of
§22.6: a consecutive-valuation component of four or more readings below the top window.

## 24. The residual class: four or more low readings in one component

Objects as in §22: seven positive integer readings, `v` the largest 2-adic valuation, top scale
`k = max(0, v − 2)`, instants `u/2^(j+3)` with `u` odd at scale `j` (the four φ(8) classes read across
`2^j` laps). The residual class: some consecutive-valuation component of readings below `k` has four or
more readings. Counts below are over primitive (gcd 1) multisets of seven readings in `1..N` unless
stated; all exact integer arithmetic.

**24.1 Census `[T exact]`** (`low_component_census_v1_N20.out`, `_N28.out`). `N = 20`: 645,482 primitive
multisets, 196,108 residual; `N = 28`: 5,295,332 and 1,558,900. In this range `k ∈ {1, 2}` only. Of the
residual, 186,063 (`N = 20`) and 1,454,945 (`N = 28`) still have a clear odd numerator at the top scale:
the union bound fails but the blocked sets overlap. The remaining 10,045 and 103,955 are *covered* at
the top scale: every odd numerator is blocked by some low reading. All covered cases have a lonely
cascade landing; changes from the bound range over 0 to 16 (`N = 20`) and 0 to 19 (`N = 28`).

**24.2 What forces the covering.** For a reading `K = 2^(k−1) a` (`a` odd) at the top scale, `u K mod
2^(k+3) = 2^(k−1)(u a mod 16)`, so `K` is blocked at odd `u` iff `u a ≡ ±1 (mod 16)` `[P]`; checked on
7,410,480 cases with no mismatch `[T exact]` (`low_component_covering_v1_N20.out`). So four readings of
valuation `k − 1` cover the top scale iff their odd parts occupy the four signed classes `±1, ±3, ±5,
±7` mod 16 `[P]` (the scale-2 criterion of §22.5 at every `k`). `[T exact, N = 20]`: at `k = 1` every
covered case is of this kind (1,620 perfect tilings with four low readings, 3,309 overlapping covers
with five or six); at `k = 2`, 300 are of this kind and 4,816 are not (210 perfect tilings with four low
readings; overlapping covers with five or six). What forces the `k = 2` covers that
are not of this kind is not understood.

**24.3 Where the isolation goes.** In every covered case found, a finer scale has a clear odd numerator:
the isolation moves off the top-scale class instants to the half-lap, quarter-lap or eighth-lap
instants between them `[T exact]` (`low_component_covered_v1_N*.out`):

| `N` | covered | least `j − k` = 1 | = 2 | = 3 | none up to `k+7` |
|---:|---:|---:|---:|---:|---:|
| 20 | 10,045 | 9,312 | 731 | 2 | 0 |
| 28 | 103,955 | 93,604 | 10,339 | 12 | 0 |
| 36 | 477,608 | 428,602 | 48,946 | 60 | 0 |

At larger valuations (30,000 draws, odd parts `< 64`, exponents `≤ 6`, seed `20261212`,
`low_component_random_v1.out`): 7,474 residual, 39 covered (`k` from 1 to 4), all 39 at `j − k = 1`.
Odd refinements also work: a clear odd numerator over `8·2^k·q` for odd `q ≤ 13` in every covered case
up to `N = 36` (`q = 3` in 444,157 of 477,608). The cascade's own landing is a single point (a wall) in
21 (`N = 20`), 3,019 (`N = 28`) and 23,899 (`N = 36`) covered cases; each of these also has a clear odd
numerator at a finer scale (whether that instant lies in a strict interval is not checked).

**24.4 Rule 10.** (a) The cases that need `j = k + 3`: 12 at `N = 28` (`low_component_exceptions_v1_N28.out`), 60
at `N = 36` (`low_component_need3_shape_v1_N36.out`). (i) All 60 have `k = 1` and the same valuation
profile: five odd readings, one reading `≡ 2 mod 4`, one of valuation 3 (at `N = 28` the reading of
valuation 3 is 8 or 24, and the 12 form six pairs differing only in that reading); (ii) what covers scales `k + 1` and `k + 2` is not identified;
(iii) not understood. (b) Single-point landings: (i) the cascade's first
lonely instant is a touching point (one reading at `1/8`, another at `7/8`); (ii) not identified; (iii) not
understood as a class.

**24.5 A complete finite check for valuations `≤ 4` `[P + T exact, complete]`.** Claim: every seven
nonzero integer readings with every 2-adic valuation `≤ 4` (no reading divisible by 32) have a clear odd
numerator `u/2^(j+3)` for some `j ≤ 5`, so the readings are all at least `1/8` from the integers there.
Proved in two layers, `KMAX = 1` (valuations `≤ 3`, scales `j ≤ 4`) and then `KMAX = 2` (valuations `≤ 4`,
scales `j ≤ 5`). Reductions, each `[P]`: (a) clearance at scales `j ≤ KMAX + 3` depends only on
`K mod 2^(KMAX+6)`; (b) a reading may be replaced by its negative (the band `[2^j, 7·2^j]` is symmetric
under `x ↦ 2^(j+3) − x`); (c) all readings may be multiplied by one odd `c` (`u ↦ u c` permutes the odd
numerators of each scale); (d) if every reading is even, `K = 2K'` with every valuation `≤ KMAX + 1`, and
the previous layer gives `u/2^(j'+3)` for `K'` with `j' ≤ KMAX + 2`, i.e. `u/2^(j'+4)` for `K` (at `KMAX = 1`
the previous layer is valuations `≤ 2`, clear at `u = 1` over 8 since `K' mod 8 ≠ 0`). So some reading is odd, and by (c) it is `1`.
The search runs over multisets of six further classes mod `2^(KMAX+6)` up to sign with valuation
`≤ KMAX + 2`, pruning by "uncovered `≤` remaining × most one reading blocks" at each scale.
- `KMAX = 1`: 60 classes, 34,327,194 nodes, no seven-tuple covered at every scale `j = 0, …, 4`
  (`scale_cover_k1_complete_v1.out`, Python; reproduced node for node by the independent C program,
  `scale_cover_complete_v1_K1.out`). Control: with scale 4 removed the search finds 640 covered tuples,
  among them `(1,5,6,7,8,11,13)` of 24.4(a); with scales `≥ 2` removed it finds 2,425,856
  (`scale_cover_k1_complete_v1_control_NS4.out`, `_NS2.out`).
- `KMAX = 2`: 124 classes, 3,147,508,129 nodes, none covered at every scale `j = 0, …, 5`
  (`scale_cover_complete_v1_K2.out`). With scale 5 removed: 3,234,279,222 nodes, still none
  (`_K2_control_NS5.out`), so when some reading is odd scale 4 suffices. Control: with scales `≥ 4`
  removed the search finds covered tuples at once, e.g. `(1,2,3,15,16,18,26)` (`_K2_control_NS4.out`).
Not in Lean: it is a search, and `native_decide` is excluded; a Lean proof would need a certified
enumeration or a structural argument. Valuations `≥ 5` (`KMAX ≥ 3`) are not covered: the same search
needs masks wider than 128 bits; from `KMAX = 1` to `KMAX = 2` the node count grew by a factor of
about 92.

Through §23 this gives `LonelyForSubject` for every subject of a commensurable arrangement `c · w`
whose readings `w i − w k` have no element divisible by 32 `[P]` (the composition with §23's Lean bridge
is not stated in Lean).

**Where this stands.** For the residual class: the top-scale covering is forced, at `k = 1`, by four
odd parts filling the four signed classes mod 16; at `k = 2` partly so and partly not understood. When
the top scale is covered, the isolation moves to a finer dyadic scale, at most three scales finer in
every case found. For readings with every valuation `≤ 4` existence is settled by the complete check
above, which is not a Lean proof. Open: valuations `≥ 5` in the residual class, a structural reason for
the finer-scale witness, and the `k = 2` covers not of the four-class kind.

## 25. Closedness (C) through the return lemma: refuted route, and what holds `[T exact; P]`

Owner, chat 2026-12-12: *"prove finitesness and then oreder-five closedness"*. Route tried: §6's return lemma. With the window law
`R_i < (3/2)^{s_i}` every visited `R` would stay below `27/8 < 4`, reading `1` would never be in the way, the cascade would be
capped (`exists_fixed_of_capped`) and land below `27/8` for every arrangement, which gives (C) of §18.6 and existence. Work by an
`n8-worker` subagent (brief audited); report `experiments/n8/lower/return/RETURN_REPORT_v1.md`; the counterexamples re-checked
by the lead (`return_witness_lead_check_v1.out`).

- **[T exact] The window law and the return lemma are false.** Readings `(1, 113/50, 337/100, 91/10)` (subject speed 1, others
  `2, 163/50, 437/100, 101/10`): word `d c b d c d` at instants `1, 110/91, 600/337, 300/113, 20/7, 1100/337, 310/91`; the returns
  at moves 5 and 6 start from `20/7` and `1100/337`, above `11/4`; the landing `310/91` equals the first lonely instant and is
  above `27/8`. Readings `(1, 227/100, 341/100, 181/20)`: landing `620/181 > 27/8`, equal to the first lonely instant. Four
  distinct readings, reading `1` sets no move, no exit tie.
- **[P] (producer, checked on cells)** On the two cells containing these witnesses the pre-return bound fails for every
  arrangement, and landings approach `31/9` (landing `31/d`, above `27/8` iff `d < 248/27`). Rule 10: (i) `d` first sets at lap 2
  with `d` just above 9, and is in the way again at lap 6 at `c`'s lap-2 exit `11/c`; (ii) forced by the cells' inequality chains
  (`d`'s lap-2 first move multiplies `R` by less than `11/9`, not `3/2`, and the later returns add more); (iii) one mechanism for the
  three refuted separator classes `c|bd`, `d|c`, `d|bc` with `s = 3`, proved for these two cells only.
- **[P] (producer, from [L] lemmas; checked [T exact] on 119,986 seeded samples)** Returns with `s = 2` obey the law: the word
  is `x y x` with `y` slower, `R_1 < 11/9`, `R_2 < 11/6`, `R_3 < 44/21`.
- **[P] (producer, from [L] lemmas; checked [T exact] on 80,000 seeded samples) Ties.** With at most three distinct readings (a
  subject with two runners at equal distance), the cascade stops within three moves, reading `1` sets no move, and the landing
  is below `9/4`. So for such subjects the slow window holds and the landing is capped uniformly: existence for them at order
  five, natively, without `existenceAtN_five`.
- **[OBS, floating-point LP, steering only]** Over every cascade cell with readings up to 50 and words up to 16 moves, the
  largest landing supremum is `31/9`, and reading `1` sets no move in any cell.
- **The other `s = 3` separator classes** are open (exact sample maxima and LP values in the report, §3 table).

**Status of (C).** Not proved. The `(3/2)^s` route is closed by the counterexamples. What (C) still needs, in this form, is a
uniform cap below `4` on the landing for four distinct readings (the slow window, §7 item 1); `31/9` is the largest value seen,
not a proved cap. Whether any landing reaches `4` is open. (C) remains the place where order-five existence sits (§19.3).
