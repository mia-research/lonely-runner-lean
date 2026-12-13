# Order six: plan for global isolation, the cascade's type reduction, and a proof of each type (v2)

**Superseded by `ORDER6_PLAN_v3.md` (E1069, 2026-12-13).**

2026-12-13. Log E1068. Supersedes `ORDER6_PLAN_v1.md` (E1067). Owner, chat 2026-12-13: *"We want a proof of
global isolation, cascade reduction of arrangement type and proof of each type for this order"*; *"no need to
push anything until we prove it"*. Order-six model under RULES v6 rule 3, not an order-eight step. Follows
`ORDER6_DISPLACEMENT_v1.md` (E1066).

Readings `1 ≤ b ≤ c ≤ d ≤ e` in units of the slowest; reciprocal coordinates `x = 1/b`, `y = 1/c`,
`z = 1/d`, `u = 1/e`; `R = 6t`. A reading `q` is clear at `R` when `6k + 1 ≤ qR ≤ 6k + 5`.

Changes from v1: trees for `b ≤ 8` (consecutive ratio `≤ 2`) are built and axiom-clean (§2); the generator now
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
| other large consecutive ratios | width lemmas to extend; trees with ratio above `2` | open |
| `b > 8`, ratios bounded | high-speed branch | open |

## 4. The high-speed branch

v1 §4 is the full record; in short:

- [OBS] Exact cascade samples (`order6_highspeed_sample_v1.out`): max landing falls with `b` in five rows from
  `[4, 8]` to `[100, 200]`, word count between 124 and 128 from `b = 8` up; that is all they show.
- [OBS] Clusters `b + δ` (`order6_cluster_probe_v1.out`): every sampled input clear before `R = 5`.
- [OBS] Common pieces (`order6_triple_piece_probe_v1.out`): 11 inputs where `{1, b, c, d}` lacks a common clear
  interval of length `2/d` in `[1, 5]`, the sufficient condition of `exists_clear_before_six`. These are
  failures of that sufficient condition, not of isolation (`e` is not sampled). Rule 10: (i) both differences
  `c − b`, `d − c` lie near `1` (exact ranges in v1 §4); (ii), (iii) not understood. Under the project rule this
  is the next step for the high-speed branch; the three-fast probe below was run before it, and does not
  resolve it.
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
- three fast readings need a bounded wait of the kind above (open);
- four fast readings (`b` large, all ratios bounded) are the core of the high-speed branch (open). The notes'
  gate theorem and re-entry lemma constrain the relay across slow gates; they do not bound the number of
  gates crossed.

## 5. Steps, in order

1. Done for `b ≤ 8`, ratio `≤ 2`. Compare the first-wall note's walls with the tree chambers. Next: boxes with a consecutive ratio in `[2, 5/2]` (where the width lemmas
   do not yet apply), sized by survey first.
2. Width: extend `chain_cd` to the remaining large-ratio cases (one large ratio; `b` small with `c/b` large),
   then decision trees with triple cells where the chain falls short.
3. High speed: first the 11 common-piece exceptions ((ii), (iii)); make the §4 reduction exact or replace it;
   prove a bounded-wait lemma for three fast readings, then the four-fast case, for `b ≥ B`; set
   the tree range to `b ≤ B`. Then decide whether the word is computable there.
4. Assemble the dispatch; `ExistenceAtN 6` and `LonelyRunnerAtN 6` from the cascade, with a dependency closure
   that excludes the BHK route (`OrderSixWholeN`, `RealSixN`) and order-five route B.
5. Types: list the words by branch, with the chamber count per word.

## 6. Not done

- The high-speed branch: no proof; the three-fast wait is a sample, not a lemma.
- Large-ratio cases outside the two width instances.
- The landing bound `R < 11` is unproved in general.
- The word on the lift cone, the slow-end cone, the width branch and the near-AP box is not computed
  (existence only); on the high-speed branch neither existence nor the word.
- The gate theorem, the re-entry lemma and the three-fast bootstrap are on paper only.
- v1's 11 common-piece exceptions: (ii) and (iii) not understood; next step for the high-speed branch.
- The first-wall note's walls against the tree chambers.
- Decision trees with triple cells for the width branch.
