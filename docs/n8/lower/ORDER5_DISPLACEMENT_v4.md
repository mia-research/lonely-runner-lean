> **Superseded by `ORDER5_DISPLACEMENT_v5.md` (2026-12-12).** Retained unchanged below as the record.

# Order five: the displacement of the AP's isolation, located by the cascade (v4)

2026-12-12. v4 supersedes v3 (retained). **v4 changes (owner, chat 2026-12-12: "Its not just AP,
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
1. **Global isolations.** `ap_global_five` `[L]`. Done.
2. **Finitely many outcome types.** Open. Exact witnesses give words of length up to 178 (§9);
   conjecture: word length is unbounded, in which case a finite list has to count the cluster chain
   as one type with its lap as a parameter. Whether the remaining types are finite is not
   established.
3. **Where the isolation goes, by type.** Done near the AP only (§5). On the 334 sampled targets
   (at most 8 per word), along straight paths from the nearest φ(5) global-isolation start, some
   global instant's component survives to the target at some scale `A ≤ 4` on 326, and at some
   scale `A ≤ 9` on 333 (§10). The cascade's landing is that surviving isolation on fewer targets
   (96 at some `A ≤ 4`); otherwise it is an earlier lonely component.

Open items:
1. **The slow window and the slowest reading.** That the landing has `R* < 4`, and that the slowest
   reading sets no move (§4's hypothesis), hold on every sample and are not proved. The return
   lemma was the cap route to them and is withdrawn; the open obligation stays.
2. **The one target with no surviving global instant** (§10): `b = 5`, `c = 1088/91`,
   `d = 106282/4277`, word `bc`. Not understood (rule 10). The 47 grid exceptions of §8 are
   superseded as a test of the frame: 303 of those 334 rounded starts were not global isolations
   (`order5_global_survivors_v1.out`). Of the 47, 7 had a rounded start that was a global isolation;
   all 7 keep a surviving global-instant component at some `A ≤ 4` in §10, and their landing is
   born on the path (a fact about the landing, not a failure of survival) `[T exact]`. For these 7:
   (ii) `[T exact]`, on these 7 straight paths: the landing's component is born where one reading's
   exit separates from a different reading's entry (events in `order5_displacement_paths_v1.out`);
   (iii) `[P]`, order five: this is the birth of §11, which covers every birth of a lonely component. Why the landing is born rather than continued from the start: not understood.
3. **Why a lonely opening always remains.** §11 derives births and deaths from the in-way test;
   it does not show that a death always leaves another lonely opening. That is the existence
   statement itself.
4. **The long words** (§9): the chain conditions are `[P]` for the word `dcb` repeated. The order
   `cdb`, the bunched `dbcdbcd` triple, and the nine long-word triples with `d/c` near 1.8 to 1.9
   are not explained.
5. **Regions.** The order-four regions table has no order-five counterpart yet.
6. **Lean for §5.** The near-AP chain is `[P]` with the stated neighbourhood.

What carries upward: W1 and W2 are `[L]` for every `n ≥ 4`. A separator table at a higher order
would be derived the same way, under the same hypothesis on the slowest reading; that is not done
here. The summed handover bound `2j ≤ n − 2` (`[P]`, E1040 amendment 1) gives `j = 1` at order
five, which is W1.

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
  opening, so that reading enters the way at the opening. A window entering the middle splits a
  component and does not remove it.
- So, as the speeds vary, the handover is forced by a reading entering the way at the opening that
  holds the isolation. If another lonely opening exists, the isolation is there; that one exists is
  not derived (§7, item 3). This is the cascade's own
  in-way test at an opening, read in the speeds instead of in `R`.

Every birth and death on the tracked paths has this form by construction (events are endpoint
meetings). Which openings remain lonely after a death is not derived (§7, item 3).
