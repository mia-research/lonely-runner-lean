# Order six: plan for global isolation, the cascade's type reduction, and a proof of each type (v6)

2026-12-13. Log E1070. Supersedes `ORDER6_PLAN_v3.md` (E1069), which superseded `ORDER6_PLAN_v2.md` (E1068) and v1 (E1067).
Owner, chat 2026-12-13: *"keep going, then do the gap lemmas, also consider your collegues notes"*; *"THen go on
to gap lemmas then lower b to 100"*. On v2's open list: *"Lets work on this"*. Earlier the same day: *"We want a proof of
global isolation, cascade reduction of arrangement type and proof of each type for this order"*; *"no need to
push anything until we prove it"*. Order-six model under RULES v6 rule 3, not an order-eight step. Follows
`ORDER6_DISPLACEMENT_v1.md` (E1066).

Readings `1 ≤ b ≤ c ≤ d ≤ e` in units of the slowest; reciprocal coordinates `x = 1/b`, `y = 1/c`,
`z = 1/d`, `u = 1/e`; `R = 6t`. A reading `q` is clear at `R` when `6k + 1 ≤ qR ≤ 6k + 5`.

Changes from v3: the lap-escape lemma and two gap boxes are in Lean, and with them `six_high_bounded` [L]:
`b ≥ 100`, `b ≤ c ≤ d ≤ e`, `d − b ≤ 8` gives a lonely instant `R ∈ [1, 5)` for every `e` (§2, §4). It covers
v3's `middle_cover` region (`b ≥ 1000`, `d − b ≤ 4`) and `MidGap`, so `MidGap` is no longer a target. Four colleague
notes weighed (§2); a test list for the colleague is `ORDER6_COLLEAGUE_TESTS_v1.md`. §3, §5, §6 updated.

Changes from v2 (kept from v3): Rule 10 for the 11 common-piece exceptions and 24 more (§4, exact per-lap pieces); the piece
lemma and three chain cones are in Lean (§2); on samples of the four-fast case with proportional ratios, every
input lacking a common `(b, c, d)` piece has bounded offsets near the AP offsets (§4); an order-six `middle`
box cover in Lean for `b ≥ 1000`, `d − b ≤ 4`, outside a gap rectangle (§4); §3, §5, §6 updated.

Changes from v1 (kept from v2): trees for `b ≤ 8` (consecutive ratio `≤ 2`) are built and axiom-clean (§2); the generator now
splits each tree into lemmas over part modules (§2, build times); width lemmas and the slow-end cone
`b ≤ 25/24` are in Lean (§2); six colleague notes are checked (§2, §4); §3 and §5 updated.

## 1. The three targets, stated

As v1 §1.

1. **Global isolation.** For every real `1 ≤ b ≤ c ≤ d ≤ e`, the cascade from `t = 1/6` reaches a fixed point
   `t_N`; then `{1, b, c, d, e}` is lonely at `t_N` and no positive lonely instant precedes it
   (`first_isolation_of_fixed`, [L]). From this, `ExistenceAtN 6` and `LonelyRunnerAtN 6` follow as at order
   five (`existenceAtN_five_C`).
2. **Type reduction.** Every input is assigned the cascade's actual move word (the readings that set its
   moves, in order). A type is a set of inputs, cut out by linear inequalities in `x, y, z, u` in every
   chamber computed so far, on which that word is the cascade's word.
3. **Each type proved.** On each type the word is followed move by move against `MomentIterationN.move`
   (`step`, `fix`) and ends at a fixed point.

At order five, route C (E1065) did 1 and 3 on a compact residual and gave existence without the word on the
analytic branches. Here the plan is to do 1 to 3 on every branch, or to name each branch where the word is not
computed.

The landing bound is not `R < 5` (E1066: refuted). Trees check `R < 11` at each leaf; that bound is a working
choice, not a claim.

## 2. What is in place

- [L] `OrderSixLiftN.lean` (E1066): `Landed6`, `landed6_of_clear`; `six_high_fast` (cone `e ≥ 5d`),
  `six_near_ap` (box around the AP). Existence and the landing, not the word.
- [L] `OrderSixActualN.lean` (E1067): the one-move engine (`clr`, `blk`, `St`, `Hit`, `step`, `fix`,
  `Lands B x y z u R`).
- [L] Trees, `Lands 11 x y z u 1` on `b` in the box, each reading at most twice the previous. Each tree
  follows the cascade from `R = 1` and proves every move and every fixed leaf; the words are found by the
  generator, not supplied (`OrderSixActB*N.lean`; engine lemmas `step`, `fix`, `lands_of_move`,
  `lands_of_fixed` checked in `routeC/order6_c_axioms_v1.out`; generator `order6_c_gen_v1.py`). `#print axioms` on all thirteen top theorems and on the slow-end cone below:
  `[propext, Classical.choice, Quot.sound]` (`routeC/order6_c_axioms_v2.out`). No `sorry`, `native_decide`
  or `admit` in the modules (the grep matches only docstrings).

  | box in `b` | theorem | states | fixed leaves | words | longest word | max landing (float) |
  |---|---|---|---|---|---|---|
  | `[1, 2]` | `treeB1_2` | 78 | 72 | 33 | 10 | 7.40 |
  | `[2, 5/2]` | `treeB2_5o2` | 307 | 273 | 104 | 15 | 8.64 |
  | `[5/2, 3]` | `treeB5o2_3` | 767 | 717 | 196 | 14 | 8.41 |
  | `[3, 7/2]` | `treeB3_7o2` | 1,402 | 1,304 | 257 | 14 | 8.19 |
  | `[7/2, 4]` | `treeB7o2_4` | 1,964 | 1,889 | 274 | 11 | 4.56 |
  | `[4, 9/2]` | `treeB4_9o2` | 2,497 | 2,360 | 247 | 11 | 3.99 |
  | `[9/2, 5]` | `treeB9o2_5` | 3,020 | 2,990 | 208 | 11 | 3.55 |
  | `[5, 11/2]` | `treeB5_11o2` | 4,251 | 4,517 | 163 | 11 | 3.19 |
  | `[11/2, 6]` | `treeB11o2_6` | 2,667 | 3,098 | 74 | 10 | 2.90 |
  | `[6, 13/2]` | `treeB6_13o2` | 2,453 | 2,800 | 97 | 10 | 2.66 |
  | `[13/2, 7]` | `treeB13o2_7` | 2,540 | 2,846 | 96 | 10 | 2.46 |
  | `[7, 15/2]` | `treeB7_15o2` | 901 | 941 | 108 | 10 | 2.56 |
  | `[15/2, 8]` | `treeB15o2_8` | 1,593 | 1,539 | 195 | 12 | 2.82 |

  Words are counted per box; a word occurring in two boxes is counted in each. A state cut by walls into several
  chambers can end in several fixed leaves, so leaves can exceed states. "Max landing" is the
  float LP's maximum of `R` over the leaf chambers, not a Lean bound; Lean proves `R < 11` at each leaf.
  Sub-box trees have more states in total than one tree over the whole box (`[2, 4]`: 4,440 against 2,653;
  `[4, 8]`: 19,922 against 10,117; `order6_survey_*_v1.out`), since each sub-box starts its own root.
- Build times, nested repo, `lake build`, 10 cores. `[1, 2]` and the four `[2, 4]` boxes as first emitted: one theorem
  per module (`order6_c_build_v1.py`, plain `linarith`): 46 s (`lake env lean`), then 260 s, 629 s, 1,175 s and
  2,016 s, single threaded, about 0.85 s per state. The three `[5/2, 4]` modules are kept in that form. With `linarith only` (below) but still one theorem, the `[2, 5/2]` module took 158 s (`lake env lean`); its
  profile (125 s run): about 60 s in `linarith` and its `ring`/`norm_num` checks, 27 s typeclass inference,
  21 s metavariable instantiation and sharing on the one proof term, all on one core. `order6_c_emit_v3.py` re-emits a saved tree with `linarith only [...]` on the support of an LP
  Farkas certificate (plain `linarith` as fallback; the LP found a support for every one of the side
  conditions) and cuts it into subtree lemmas binned into part modules of about 200 proof lines. `[2, 5/2]`: 12
  lemmas, 4 parts, 63 s. The eight `[4, 8]` boxes: 811 lemmas, 184 part modules, one `lake build` call,
  1,841 s wall.
- [L] `OrderSixWidthN.lean` (commit `5718244f`, `routeC/order6_width_axioms_v1.out`): `full_band` (an
  interval of length `≥ 10/q` holds a whole clear band of `q`); `chain_cd` (if `1, b` are clear on
  `[u, v] ⊆ [1, 5]` with `v − u ≥ 10/c` and `5c ≤ 2d`, a band of `c` holds a band of `d`, which holds an
  `e`-clear instant, so some `R ∈ [1, 5)` is lonely); instances `six_wide_high` (`5/2 ≤ b`, `5b ≤ 2c`,
  `5c ≤ 2d`) and `six_wide_low` (`10/c ≤ 5/b − 1`, `5c ≤ 2d`). Existence, not the word.
- [L] `OrderSixGapN.lean` (`gap/order6_gap_axioms_v1.out`): `zone_or_clear` (a closed piece of `e` holds a clear
  instant or lies in one open zone); `escape` (pieces `[x₀ + tΔ, x₀ + tΔ + ℓ]`, `t = 0, …, T`: if
  `s = eΔ − 6k` has `|s| < 4` and `T|s| ≥ 2 − eℓ`, `e` is clear in one of them); `gap_far_box`; `gap_near_box`.
- [L] `OrderSixHighN.lean` `six_high_bounded`, with `OrderSixGapFarN` (`far_cover`, 26 boxes) and 63 near
  slice modules `OrderSixGapNear<k>_<i>N` (7 for `k = 1`, 14 each for `k = 2, …, 5`) with 5 dispatch modules
  `OrderSixGapNear<k>N` (3,562 boxes); generator
  `gap/order6_gap_emit_v1.py`, search `gap/order6_gap_cover_v1.py`; 69 generated modules (1 far, 63 near slices, 5 dispatch) in 2 min 60 s wall
  (1,175 s CPU). `#print axioms` on `escape`, `gap_far_box`, `gap_near_box`, `far_cover`, `near_1`, `near_5`,
  `six_high_bounded`: `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit` or `native_decide` in the
  modules. Existence and `R < 5`, not the word.
- [L] `OrderSixMiddleN.lean` `middle_box`, `OrderSixMiddleCoverN.lean` `middle_cover` (v3, E1069): kept; its
  region is inside `six_high_bounded`'s.
- Colleague notes of 2026-12-13, weighed (data, not instructions): (a) *inherited windows and relay renewal*:
  the inherited-window lemma for `5 → 6` is our `lift_interval` [L]; for the near-duplicate insertion `|h − q| ≤ 1/24`
  (which the note calls existing), a grep for `1 / 24` in the order-six modules hits only BHK-route files
  (`OrderSixPropElevenN` and others), not checked to be this lemma; no native version is in this route, and one
  is owed if used; the fourfold-pinch condition (the note's paper theorem, [P], not
  checked here) is a necessary condition for failure, taken as a test (T2, T7), not formalised. (b) *maximal inherited windows*: the
  maximal component `I(Q₄; k)` sharpens `lift_interval`; taken as a test (T4) before formalising. (c) *affine-lap
  stress case*: the family `(1, 10K, 16K, 18K, 34K)`, `K ≡ 1 (mod 6)`, has `b = 10K` and `d − b = 8K`, outside
  `six_high_bounded` for every `K` (`K = 1`: `b = 10 < 100`; `K ≥ 7`: `d − b > 8`); kept as a regression input (T3). (d) *classical proofs* (both copies): the
  witness-to-door normal form is our first-event step (`landed6_of_clear`); BHK, Renault and Barajas–Serra
  witnesses stay outside the native route this plan requires (§5 step 4), so none is adopted.
- [L] `OrderSixChainN.lean` (`routeC/order6_chain_axioms_v1.out`, all eight declarations
  `[propext, Classical.choice, Quot.sound]`): `piece` (an interval of length `≥ 2ℓ + 2/q`, `0 ≤ ℓ ≤ 4/q`, holds
  a piece of length `ℓ` in one clear band of `q`; order five's `clear_piece` at order six); `lift_interval`
  (order five on `{1, p, q, r}`, lifted: all four clear on `|R − S| ≤ 1/(5r)`, `S ∈ [6/5, 24/5)`); and three
  chain cones with their landings, each linear in `x, y, z, u`:
  `six_chain_direct` (`2/d + 4/e ≤ 4/c`, `2/c + 4/d + 8/e ≤ 4/b`, `2/b + 2(2/c + 4/d + 8/e) ≤ 4`),
  `six_chain_lift1` (`2/d + 4/e ≤ 4/c`, `1/c + 2/d + 4/e ≤ 1/(5b)`), `six_chain_lift2`
  (`1/d + 2/e ≤ 1/(5c)`). Existence and the landing, not the word.
- [L] `OrderSixSlowN.lean`: `six_slow_end`, `six_slow_end_landed`. For `1 ≤ b ≤ 25/24` and any
  `b ≤ c ≤ d ≤ e`: order five (route C, `landed_sorted`) gives `R₅ ∈ [1, 4)` with `{1, c, d, e}` lonely; at
  `S = 6R₅/5` those four are clear at order six and `6/5 ≤ bS < 5`. From a colleague note (below), re-proved.
  Unbounded in `c, d, e`. Existence and landing, not the word.

Colleague notes relayed by the owner on 2026-12-13, checked here:

- [T exact] "Order-six AP first-wall cascade split" (E1067, carried from v1 §2): prefix `1 → 7/e → 7/d`, the
  wall `7c = 5d`, and the table at `7/c` (walls `7b = 5c`, `7e = 11c`, priority `7/b > 13/e`) hold at all
  5,832 points of a rational grid of its box with `e > 5` (`order6_first_wall_v1.out`). Grid points only. Two of
  its traces have `b > 2`; its walls are not yet compared with the chambers of the trees now built
  (open).

- [T exact] "Gate crossing" note: `(1, 2, 3, 37/10, 501/100)` has `R = 1`, `25/e` and `R = 5` all blocked
  and lands at `13/3` (seven moves, blockers `e, d, c, e, b, {d,e}, c`) (`order6_notes_check_v2.out`). So
  blocked anchors do not force a failure; E1066 claimed them only as present at the failures found.
- [P; OBS] "Slow-gate overtakers" note: the gate theorem (a move from `x ≤ 5` past `5` lands in `(5, 7)`;
  every state in `(5, 77/13]` moves to `7`; a first crossing whose setter is in lap `≥ 2`, or in lap 1 with
  `q ≥ 13/11`, is followed by `7`), checked on paper; random states with readings `≥ 1`: 558 crossings and
  20,000 states in `(5, 77/13]`, no exception (`order6_notes_check_v2.out`). Rule 10 for an earlier run with readings
  below `1` (outside the note's hypotheses), which gave 841 crossings past `7` and 2,374 states not moving to
  `7`: (i) readings below `1`; (ii) in every one of them the largest exit is set by a reading `q < 1`, whose
  open zone has width `2/q > 2`, so the note's width step (zone width `≤ 2`) fails
  (`order6_gate_below_one_v1.out`); (iii) one mechanism, absent for normalised inputs, where every reading is `≥ 1`. Not in Lean.
- [T exact] "Post-gate selectors" note: the cone (4)–(5) holds at the E1066 witness, certifying its last two
  moves `7 → 37/e → fixed`. Its finite-horizon section is a statement about what a survey can and cannot
  certify; nothing to check numerically.
- [T exact; OBS] "Three-fast bootstrap" note: the input `(1, 1, 12, 38/3, 40/3)` has `[14/5, 16/5]` fully
  blocked and lonely times in `[1, 5)` (first piece `[13/12, 51/40]`). The cone `c ≥ 25b`,
  `1/d + 1/e < 1/c`: 3,000 sampled inputs, each with a clear instant in `[1, 5)`. The cone is not in Lean.
- [T exact on sampled points] "Gate-spanning chamber" note: on `b = 2`, `615/212 ≤ c ≤ 3`,
  `37/10 ≤ d < 19/5`, `5 < e ≤ 501/100`, the seven-state prefix, the blocker set at `7/2` (`{d, e}` exactly when
  `d < 26/7`), and the dichotomy at `W = 13d − 17c` (land at `13/c` if `W ≤ 0`; at `37/e` after ten moves if
  `W > 0`) hold at 4,016 points (14 on the wall) and 1,500 points aimed at `W > 0`
  (`order6_notes_check_v3.out`). The chamber lies in the `[2, 5/2]` box, so `treeB2_5o2` [L] covers it; the
  note's interval proof is not separately in Lean.
- [T exact on sampled points] "Multi-interval handover" note: the AP bridge on `(1, 2, 3, 4, e)`,
  `5 < e ≤ 51/10` (`13/e ∈ (5/2, 7/2)`, `b` the only blocker there, landing `25/e`), 2,000 values of `e`;
  the 25/24 cone, 3,000 inputs (now [L], above). Its re-entry lemma (a fast zone crossing a slower reading's
  entry edge lands inside that reading's zone) is checked on paper [P]; not in Lean.

## 3. Dispatch: where each input goes

| region | branch | gives |
|---|---|---|
| `e ≥ 5d` | `six_high_fast` [L] | existence, landing below `5`; word not computed |
| `b ≤ 25/24` | `six_slow_end` [L] | existence, landing below `5`; word not computed |
| `b ≤ 8`, consecutive ratios `≤ 2` | trees [L] | the word, each type proved |
| `5b ≤ 2c` and `5c ≤ 2d`, with `5/2 ≤ b` or `10/c ≤ 5/b − 1` | width [L] | existence; word not computed |
| the three chain cones (§2) | `six_chain_*` [L] | existence, landing below `5`; word not computed |
| `b ≤ 8`, some consecutive ratio above `2`, outside the cones | more chain cones or trees with a larger ratio cap | open |
| `b > 8`, some consecutive ratio large, outside the cones | more chain cones; the `c/b`-large residual (§5 step 3(c)) | open |
| `b ≥ 100`, `d − b ≤ 8` (any `e ≥ d`) | `six_high_bounded` | [L], existence, `R < 5`; word not computed |
| `8 < b < 100`, ratios bounded | far/near boxes at lower `B` (§4), or trees | open |
| `b ≥ 100`, `d − b > 8`, `e < 5d` | offsets proportional to `b` (§4) | open |

## 4a. The high-speed branch on the `b`-lattice (new in v5, E1087)

Owner, chat 2026-12-14: *"Order six high speed"*.

**The object.** For a fixed `b`-phase `φ ∈ [1, 5]` the instants `R_j = (6j + φ)/b` in `[1, 5]` clear the readings
`1` and `b`. At them each other reading `q` has phase `(q/b)(6j + φ)`: a walk mod `6` with step `6·(q/b)`. A
reading with `q/b` an integer `k` is **frozen** at phase `kφ`; one with `q/b` near `k` moves slowly. This is the
phase locking of the 2026-12-13 notes (E1085), read on the `b`-lattice.

- [L] `NestedEscapeN.lean` (nested 2370a304, `highspeed/nested_escape_axioms_v1.out`):
  - `frozen`: `qτ ∈ ℤ` ⇒ the phase is the same at every lattice instant.
  - `nested_escape`: two walks. A return time `q` of the first walk (`|qα − z| ≤ ε`), the second walk not locked
    at `q` (`circDist(qβ) > 0`), and the first clear with margin `Kε` give an instant clearing both within
    `K = max 1 ⌈2/(n·circDist(qβ))⌉` returns. Every order `n ≥ 4`.
- [T exact on samples] `highspeed/order6_bcentre_v1.out`, `order6_bphase_v1.out`. Samplers as in E1086: regions
  `8 < b < 100` (C, 3,000), `100 ≤ b ≤ 1000`, `d − b > 8` (D, 1,500), small offsets `c − b, d − b, e − b ≤ 6` (S, 3,000).
  - `φ = 3` alone clears `c, d, e` at some `R_j` in 2,870, 1,495 and 2,963.
  - `φ ∈ {2, 3, 4}`: failures 6, 0, 0.
  - `φ ∈ {3/2, 2, …, 9/2}`: failures 0, 0, 0.
- Rule 10 for the `φ = 3` failures (172) and the six `φ ∈ {2, 3, 4}` failures (details in E1087):
  - (i) In 116, some ratio `q/b` is within `1/b` of an even integer (C: 111 of 130; D: 5 of 5). The other 56 (19 in C, all 37 in S) have small offsets. Of the six, five have `e/b` within `0.2/b` of `6`; the sixth has `d/b` near `2` and `e/b` near `5`.
  - (ii) [P] exact case only: with `q = kb`, `kb` an integer multiple, `qR_j ≡ kφ (mod 6)` at every `R_j`; at `φ = 3` and `k` even, `q` is blocked at every one, and at `k = 6` every integer `φ` is blocked while `φ = 3/2` is not (`9 ≡ 3`). That the near-integer ratios behave the same is [OBS]. The 56 small-offset failures and the sixth: not understood.
  - (iii) [OBS] Nearly frozen phases for the 116 and the five. The 56 and the sixth: unresolved.
- **Route (open).** Choose `φ` to clear the frozen and nearly frozen readings with margin; let the moving readings
  escape along the lattice by `nested_escape` (and its many-walk form `multi_escape`, [L] in v6). Owed:
  - a lap budget: the returns used must fit in `[1, 5]`, about `2b/3` lattice instants, which is small for `b < 100`;
  - ~~the three-walk lemma~~ [L] in v6: `NestedEscape.multi_escape` / `three_escape` (nested 80e853d9, E1088);
  - the case where two moving walks lock together at a common return time (near a grid of order `r` with `b`).

## 4b. The certificate test of `three_escape` (new in v6, E1088)

- [T exact on samples] `highspeed/order6_three_escape_cert_v1.out`. Certificate: `φ ∈ {3/2, …, 9/2}`, a start
  instant, a return time `Q ≤ 30`, one mover among `c, d, e`, the other two returning, and every instant used within
  `[1, 5]`. Found in 577 of 600 (C), 300 of 300 (D), 556 of 600 (S). `Q = 1` is the most frequent in every region.
- Rule 10 (`highspeed/order6_three_escape_rule10_v1.out`), 67 inputs without a certificate:
  - (i) C: 21 of 23 have at most 15 lattice instants in `[1, 5]` (`b` from 8.5 to 27); the other 2 (17 and 19 instants): no feature identified, unresolved. S: 34 of 44 have two of
    `c, d, e` within `1/2` of each other; the other 10 have small lattices (5) or a gap below `1.02` (5).
  - (ii) Not understood. Candidates, not derived: the lap budget for the small lattices; for a close pair, two
    walks whose steps differ by `gap/b` move together, which `three_escape` (one mover) does not cover.
  - (iii) Not decided. Unresolved.
- Owed: the lap budget; the two-mover case of a close pair (a pair walk, then one mover); the step from these
  sampled certificates to a covering of the region.

## 4. The high-speed branch

**Sizing after the chain cones** (`order6_chain_cover_v1.out`; exact rational tests of the cone conditions, not
of the cascade; `b` and ratios log-uniform; two independent draws). `b ∈ [1, 8]` with ratios in `[1, 2]`: 0 of
20,000 uncovered (trees). Ratios in `[1, 50]`: 581 and 591 of 20,000 uncovered for `b ∈ [1, 8]`, 465 and 452 for
`b ∈ [1, 10⁶]`, with `c/b` up to about 49; uncovered inputs occur with every pattern of which consecutive ratios
exceed `2`, including all three above `2` (8 of 591 for `b ≤ 8`). Ratios in `[1, 3]`, `b ∈ [1, 10⁶]`: 10,245 of
20,000 uncovered. [OBS]

**The common-piece exceptions, Rule 10** (the 11 of v1 §4 and 24 from the ratio probe below;
`order6_common_piece_rule10_v2.out`, exact rationals). Write `c = b + p`, `d = b + D`. For each input and each
lap `j` of `b` meeting `[1, 5]` the artifact gives the exact common clear piece of `b, c, d` in that lap and in
`[1, 5]`, and the exact spread `s_j` (shortest arc, mod 6, holding `0, pR_j, DR_j`) at the lap's first instant
`R_j = max((6j + 1)/b, 1)`.
(i) `p ∈ [0.70, 1.98]`, `D ∈ [1.87, 2.97]`; the 11 lie in `p ∈ [0.71, 1.24]`, `D ∈ [1.87, 2.13]`.
(ii) [T exact on the 35 inputs] In every input no lap holds a common piece of length `2/d`. The lap with the
longest piece has spread between `2.002` and `2.265` at its start. The first lap is cut by `R = 1` in 27 of the 35.
At the midpoint of each lap's longest common piece the spread is at least `2` in 2,481 of the 2,489 laps that have
a common piece. [P, heuristic, not measured] With frozen offsets a spread of at least `2` would give a common
piece of at most about `2/d` (the v1 script calls this the prediction). What forces the short pieces is not
understood: the heuristic is not measured, and it fails in the 8 laps with midpoint spread below `2` and a piece still shorter than `2/d`, and the one lap after
the first whose start spread is below `2` (the offsets move within a lap, by `6D/b`, from `0.0097` to below `0.42`,
per lap, and that motion is not measured against the piece). For the 16 inputs with `D < 2` the interval
`[1, 2/D)`, where the spread `DR` of the first lap can be below `2`, is shorter than one lap `6/b`.
(iii) The AP offsets `p = 1`, `D = 2` (readings `b, b + 1, b + 2`) give spread `2` at `R = 1` and `R = 5`, the two
φ(6) anchors (`order6_common_piece_rule10_v1.out`, spread minimised over a grid of 4,001 values of `R`). The
identification with E1066's AP obstruction is by this numerical match; it is not derived.
Grid map (`order6_common_piece_rule10_v1.out`, `(p, D)` in steps of `1/20`, `p ≤ 8`, `D − p ≤ 8`, spread
minimised over 401 values of `R ∈ [1, 5]`): 22 of 25,760 points have minimum above `2`, all with `D` between
`2.05` and `3.15` (families near `D = 2`, `D = 3p`, `D = 3p/2`). [OBS]

**Proportional ratios** (`order6_piece_ratio_probe_v1.out`, exact clear sets): `b ∈ [40, 80]` and `[200, 400]`,
`c/b, d/c ∈ [1, 2]`: 7,000 inputs, every one has a common `{1, b, c, d}` piece of length `2/d` in `[1, 5]` (then
any `e ≥ d` is handled by `exists_clear_before_six`). With ratios in `[1, 1.1]` (`b ∈ [40, 80]`) 23 of 4,000
lack one, and with ratios in `[1, 1.02]` (`b ∈ [1000, 2000]`) 1 of 3,000; every one of these 24 has
`c − b ∈ [0.70, 1.98]` and `d − b ∈ [1.92, 2.97]`, all offsets below `3`, a wider range than the 11 (Rule 10 above covers all 35). [OBS]
So on these samples the four-fast problem splits as order five's did: generic inputs have a common
`(b, c, d)` piece (order five: `middle`), and a bounded neighbourhood of the AP offsets needs `e` treated
jointly (order five: `gap_low`, `gap_mid`, `gap_high`, for `c − b ∈ [8/9, 12/11]`).

**Order-six `middle` on bounded offsets: a box cover in Lean** [L] (`OrderSixMiddleN.lean`: `middle_box`;
`OrderSixMiddleCoverN.lean`: `middle_cover`; sixteen generated modules `OrderSixMid_i_kN.lean`;
`middle/order6_middle_axioms_v1.out`: both `[propext, Classical.choice, Quot.sound]`). `middle_box`: given `B > 0`,
a target `R*` with `1 ≤ R*` and `R* + 8/B ≤ 5`, a `b`-phase `φ₀ ∈ [1, 3]` and integers `m, m'` with
`6m + 1 − φ₀ ≤ p₀R*`, `p₁(R* + 6/B) ≤ 6m + 3 − φ₀` and the same for `D₀, D₁` with `m'`, every `b ≥ B` with
`c − b ∈ [p₀, p₁]`, `d − b ∈ [D₀, D₁]` (`0 ≤ p₀`, `0 ≤ D₀`) has a lonely instant `R ∈ [1, 5)`: at
`R₀ = (6j + φ₀)/b`, `j = ⌈(bR* − φ₀)/6⌉`, the readings `b, c, d` are clear on `[R₀, R₀ + 2/d]` in laps
`j, j + m, j + m'`, and `e` has a clear instant there. `middle_cover`: for `b ≥ 1000`, `b ≤ c ≤ d ≤ e`,
`d − b ≤ 4`, lonely at some `R ∈ [1, 5)` or `(c − b, d − b)` lies in `MidGap = [21/32, 69/32] × [127/64, 103/32]`.
The boxes come from the search `middle/order6_middle_cover_v1.py` (`middle/order6_middle_cover_K4_B1000.out`: 527
boxes, 129 targets `R*`; 599 unresolved boxes of side `1/64`, inside `MidGap`) and are emitted by
`middle/order6_middle_emit_v1.py`; build 4 min 32 s wall. Of the 35 exceptions above, 25 lie in `MidGap`; the
other 10 have `d − b < 127/64` and `b < 1000` (34 of the 35 have `b < 1000`). Not covered: `b < 1000`, `d − b > 4`,
and `MidGap`.

**Gap lemmas: lap escape, far box, near box** [L] (`OrderSixGapN.lean`, `OrderSixHighN.lean`). Write
`k = round(e/b)` and `E' = e − kb`, so `|E'| ≤ b/2`. *Far:* if `b, c, d` are clear on `[x_t, x_t + λ/d]`,
`x_t = (6(j + t) + φ)/b`, for every lap `t ≤ T = ⌊Wb/6⌋`, then `e`'s phase at `x_t` moves by `s = 6E'/b` per lap
(`|s| ≤ 3`), and `escape` gives a clear instant of `e` unless `T|s| < 2 − eℓ`, which forces
`|E'| < (2 − λ)/(W − 6/B) = Em`. The box conditions are linear: `φ ∈ [1, 5 − λ]`,
`6m + 1 − φ ≤ p₀S`, `p₁(S + W + 6/B) ≤ 6m + 5 − λ − φ` (and `D` with `m'`), `S ≥ 1`,
`S + 6/B + W + λ/B ≤ 5`. *Near:* `e = kb + E'` with `E'` in a box; `eR₀ = k(6j + φ) + E'R₀`, so a point
condition on four phases, `kφ + E'R₀` for `e`, with `E'R₀` bounded at both ends of `[S, S + 6/B]`.
`e ≥ 5d` is `six_high_fast`; otherwise `e/b < 27/5` gives `k ∈ {1, …, 5}`. With `λ = 1/4`, `W = 1/8`, `B = 100`:
`Em = 350/13`; on `0 ≤ c − b ≤ d − b ≤ 8` the far cover has 26 boxes and the near covers 3,560 boxes in the
unsliced search (`gap/order6_gap_cover_scan_v1.out`), 3,562 as emitted with `E'` cut into slices of width `4`;
none unresolved. On `MidGap` at `B = 1000` the same search needs 1 far box and
74 near boxes (`gap/order6_gap_cover_MidGap_B1000.out`). Scan (`gap/order6_gap_cover_scan_v1.out`, search only):
at `B = 1000` offsets up to `16` close; at `B = 100` offsets up to `16` leave 857 far boxes unresolved.
The 35 exceptions above: 3 have `b ≥ 100` (and `d − b ≤ 8`), so are covered by `six_high_bounded`; 32 have
`8 < b < 100`.

**Retracted before commit: a short-window obstruction for three fast readings.** A draft of this plan said that
three fast readings with offsets near `0, 2, 4` have no common clear point on a short window. That is false in
the slow-offset picture: three points on a circle of length `6` have a largest gap of at least `2`, so they fit in
one clear band of length `4`. The attempted witness (`order6_short_window_v1.out`: `c = 100`, `d = 302/3`,
`e = 30401/300`, window `[59/20, 61/20]`) has common clear pieces in the window. v2's three-fast wait item
stays open.

The earlier record (v2 §4):

v1 §4 is the full record; in short:

- [OBS] Exact cascade samples (`order6_highspeed_sample_v1.out`): max landing falls with `b` in five rows from
  `[4, 8]` to `[100, 200]`, word count between 124 and 128 from `b = 8` up; that is all they show.
- [OBS] Clusters `b + δ` (`order6_cluster_probe_v1.out`): every sampled input clear before `R = 5`.
- [OBS] Common pieces (`order6_triple_piece_probe_v1.out`): 11 inputs where `{1, b, c, d}` lacks a common clear
  interval of length `2/d` in `[1, 5]`, the sufficient condition of `exists_clear_before_six`. These are
  failures of that sufficient condition, not of isolation (`e` is not sampled). Rule 10 (above): (i) for all
  35; (ii) the outcome is exact on the 35, what forces it is not understood (a heuristic, and 9
  laps against it); (iii) a numerical match, not derived.
- [conjecture] The reduction near `R = 1` (`R = 1 + s/b`, phases at rates `q/b`, a circular gap `≥ 2` among the
  four phases mod 6). Whether it can be made exact for `b ≥ B` with explicit `B`, and whether it names the
  cascade's word, is open.

New:

[OBS] `[8, 16]` tree survey (`order6_survey_8_16_v1.out`, float LP, consecutive ratio `≤ 2`): 156,817
states, 143,112 terminal chambers; no chamber where the slowest reading sets a move. Tree counts per doubling
of `b` (one tree per box): 78, 2,653, 10,117, 156,817. Four boxes give no growth law; they show the count
rising with `b`. Trees are not planned to reach `b → ∞`; a high-speed branch is needed, as at order five
(`b ≥ 40`).

[OBS] Three comparable fast readings from an arbitrary start (`order6_three_fast_wait_v1.out`): readings
`1 ≤ d ≤ 5/2`, `d ≤ e < 5d` in units of the slowest of the three, start `s₀ ∈ [0, 600]`, 40,000 inputs: the
first instant `≥ s₀` clearing all three came within `6.052` (in units of `1/c`), worst over both seeds. If a
bound of this kind is proved, a lower-pair clear interval of that length settles three fast readings; that is
the shape of the step from the two-fast case (`chain_cd`) to the three-fast case.

The structure to prove, from the notes and the trees:

- two fast readings are settled by `chain_cd`'s last link (a whole band of `d` holds an `e`-clear instant);
- three fast readings need a bounded wait of the kind above (open). In the slow-offset picture three offsets
  always fit in one band (largest gap `≥ 2`), so a common clear phase exists in every lap there [P]; for general
  ratios only the probe's [OBS] `6.052`;
- four fast readings (`b` large, all ratios bounded) are the core of the high-speed branch (open). The notes'
  gate theorem and re-entry lemma constrain the relay across slow gates; they do not bound the number of
  gates crossed.

## 5. Steps, in order

1. Done for `b ≤ 8`, ratio `≤ 2`. Compare the first-wall note's walls with the tree chambers. Next: boxes with a consecutive ratio in `[2, 5/2]` (where the width lemmas
   do not yet apply), sized by survey first.
2. Width: extend `chain_cd` to the remaining large-ratio cases (one large ratio; `b` small with `c/b` large),
   then decision trees with triple cells where the chain falls short.
3. High speed, on order five's template: (a) an order-six `middle`: for `b ≥ B` and `(c − b, d − b)` outside an
   explicit bounded neighbourhood of the AP offsets, laps `j, j + m, j + m'` of `b, c, d` with a common piece of
   length `2/d`, chosen by explicit ceilings (done for `b ≥ 1000`, `d − b ≤ 4`: `middle_cover` [L]); (b) `gap`
   lemmas with `e` included: done as the far/near pair, `six_high_bounded` [L] for `b ≥ 100`, `d − b ≤ 8`; next,
   `8 < b < 100` (lower `B`; the far lemma needs `W > 6/B`) and `d − b > 8` with bounded ratios; (c) the
   `c/b`-large residual (`{c, d, e}` close, above a large gap) with a three-fast wait lemma inside the lift
   interval; set the tree range to `b ≤ B`. Then decide whether the word is computable there. The §4 reduction
   near `R = 1` is kept as a conjecture; step 3 now follows order five's template instead of making it exact.
   (Rule 10 for the exceptions: (i) done, (ii) and (iii) partly open (§4); v2 recorded that the three-fast
   probe was run before it, out of order.)
4. Assemble the dispatch; `ExistenceAtN 6` and `LonelyRunnerAtN 6` from the cascade, with a dependency closure
   that excludes the BHK route (`OrderSixWholeN`, `RealSixN`) and order-five route B.
5. Types: list the words by branch, with the chamber count per word.

## 6. Not done

- The high-speed branch: `six_high_bounded` [L] for `b ≥ 100`, `d − b ≤ 8`; `8 < b < 100` and `d − b > 8` (ratios
  bounded, `e < 5d`) have no proof. The three-fast wait is a sample, not a lemma.
- Large-ratio cases outside the width instances and the three chain cones (591 of 20,000 sampled for `b ≤ 8`).
- The landing bound `R < 11` is unproved in general.
- The word on the lift cone, the slow-end cone, the width branch, the chain cones and the near-AP box is not
  computed (existence only); on `six_high_bounded` existence only; on the rest of the high-speed branch neither.
- The gate theorem, the re-entry lemma and the three-fast bootstrap are on paper only.
- The first-wall note's walls against the tree chambers.
- Decision trees with triple cells for the width branch.
