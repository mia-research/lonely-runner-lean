# Order five in Lean, route C: the cascade's actual moves on the compact residual (v1)

2026-12-13. Log E1065. Owner, chat 2026-12-13: *"Rebuild route C, the cascade type tree, in Lean"*.
Companion to `ORDER5_LEAN_PLAN_v2.md` (route B, E1064). Order-five model under RULES v6 rule 3; not an
order-eight step.

## 1. What is proved [L]

Nested repo `LonelyRunner/`, namespace `LRC.SpecN.OrderFiveActual`, new modules:

| module | content |
|---|---|
| `OrderFiveActualN.lean` | one move of `MomentIterationN.move` in reciprocal coordinates: `clr`, `blk`, `step`, `fix`, `Lands` |
| `OrderFiveActLowN.lean`, `OrderFiveActMidN.lean`, `OrderFiveAct13N.lean`, `OrderFiveAct20N.lean`, `OrderFiveAct30N.lean` | generated actual-cascade trees `treeB`, `treeL`, `treeN4_8`, `treeN8_13`, `treeN13_20`, `treeN20_30`, `treeN30_40` |
| `OrderFiveActWidthN.lean` | generated width trees `widthWB`, `widthWA` |
| `OrderFiveRouteCN.lean` | band lemmas, dispatch `landed_sorted`, `landed3`, `cascade_landed`, `existenceAtN_five_C`, `lonelyRunnerAtN_five_C` |

`Landed ds`: there is `N` with `t_N = move^[N](1/5)` fixed by the move, `ds` lonely at `t_N`, `t_N < 4/5`, and
`t_N ≤ s` for every positive `s` at which `ds` is lonely.

- `landed_sorted`: `Landed {1, b, c, d}` for every real `1 ≤ b ≤ c ≤ d`.
- `cascade_landed`: `Landed ds` for every finite `ds` of readings `≥ 1` with `1 ∈ ds`, `card ds ≤ 4`.
- `existenceAtN_five_C : ExistenceAtN 5`; `lonelyRunnerAtN_five_C : LonelyRunnerAtN 5`.

Gate: `lake build LonelyRunner.LRC.Spec.OrderFiveRouteCN`: 2,589 jobs. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for 18 theorems (`experiments/n8/lower/order5_routeC/order5_c_axioms_v1.out`).
Dependency closure (`order5_c_depclosure_v1.out`): the closures of `lonelyRunnerAtN_five_C`, `existenceAtN_five_C`, `cascade_landed`, `landed_sorted`, `treeN30_40`, `widthWA` (12,332 to 13,103 constants) contain none of `existenceAtN_five`, `existenceAtN_four`, `five_first_isolation`, `target_forms_agree`, `LRC.OrderFiveN.lonelyRunnerAtN_five`, `certA`, `certB`, `first_window_sorted`, all present in the environment of the check (route B is imported there). No `sorry`, `admit`, `native_decide` or new
axiom in the eight files.

The first-lonely-time clause of `Landed` closes plan v2 §5 item 1 for every input, by
`first_isolation_of_fixed`; it does not depend on which branch of the dispatch is taken.

## 2. The route

**Dispatch** (input speeds only; overlaps on closed faces are allowed):

| inputs | branch | what it gives |
|---|---|---|
| `40 ≤ b`, `c ≤ 2b` | `high_speed` (E1064) | a clear instant in `[1, 4)` |
| `2b ≤ c`, and `40 ≤ b` or `8/3 ≤ b` or `12 ≤ c` | `separated` (E1064) | a clear instant in `[1, 4)` |
| otherwise `d ≥ 2c` | `widthWB` (`2b ≤ c`), `widthWA` (`c ≤ 2b`) | a pair cell of `1, b, c` of length `≥ 1/c ≥ 2/d` |
| `d ≤ 2c`, `b ≤ 8/3`, `2b ≤ c ≤ 12` | `treeB` | the actual landing |
| `d ≤ 2c`, `b ≤ c ≤ 2b`, `b ≤ 4` | `treeL` | the actual landing |
| `d ≤ 2c`, `b ≤ c ≤ 2b`, `4 ≤ b ≤ 40`, `(c − b)(b + 5) ≤ b` or `3b ≤ (c − b)(3b − 10)` | `middle` (E1064) | a clear instant in `[1, 4)` |
| `d ≤ 2c`, `4 ≤ b ≤ 40`, neither | band lemma, then `treeN4_8` … `treeN30_40` by `b` slab | the actual landing |

A clear instant in `[1, 4)` gives the landing through `first_window_landing` (E1062). The tree branches
compute the landing itself.

**Actual-cascade trees.** A state is `R = a·w`, `w ∈ {1, x, y, z}`, `x = 1/b`, `y = 1/c`, `z = 1/d`. Reading
`u` is in the way at `R` iff `(5l − 1)·u < a·w < (5l + 1)·u` for an integer `l`; it exits at `(5l + 1)·u`. It
is clear iff `(5j + 1)·u ≤ a·w ≤ (5j + 4)·u`. All four readings, the slowest included, are classified at every
state by `le_or_gt` / `lt_or_ge` splits, so a wall (a reading exactly at a zone edge) is a branch of its own
and is followed, not dropped. The largest exit is chosen by `le_total`; at a tie both branches give the same
move. `step` proves the move; `fix` proves the fixed point and `R < 4`. No word list, setter priority or move
count is supplied: the tree discovers them.

| tree | domain | states | fixed leaves | splits | distinct words | longest word | sup landing `R` [OBS, float] |
|---|---|---:|---:|---:|---:|---:|---:|
| `treeB` | `b ≤ 8/3`, `2b ≤ c ≤ 12`, `c ≤ d ≤ 2c` | 29 | 39 | 38 | 6 | 3 | 2.25 |
| `treeL` | `b ≤ 4`, `b ≤ c ≤ 2b`, `c ≤ d ≤ 2c` | 69 | 84 | 83 | 23 | 6 | 3.375 |
| `treeN4_8` | `4 ≤ b ≤ 8`, band polygon | 262 | 283 | 282 | 40 | 8 | 2.333 |
| `treeN8_13` | `8 ≤ b ≤ 13`, band polygon | 249 | 211 | 210 | 47 | 10 | 2.234 |
| `treeN13_20` | `13 ≤ b ≤ 20`, band polygon | 279 | 244 | 243 | 22 | 8 | 1.825 |
| `treeN20_30` | `20 ≤ b ≤ 30`, band polygon | 429 | 370 | 369 | 17 | 10 | 1.708 |
| `treeN30_40` | `30 ≤ b ≤ 40`, band polygon | 533 | 474 | 473 | 16 | 10 | 1.436 |
| total | | 1,850 | 1,705 | 1,698 | 60 | 10 | |

A word is the sequence of setters (`x`, `y`, `z`, `1`) of the moves from `R = 1`; the empty word is
`R = 1` lonely. The slowest reading sets no move in any tree. The words are a description of the leaves of
these trees on these domains, not a cap at other inputs.

**Band lemmas** (`band4_8` … `band30_40`). Where `middle` does not apply, `b/(b + 5) < c − b < 3b/(3b − 10)`.
On a slab `b ∈ [b₀, b₁]` that gives `b + g₁ ≤ c ≤ b + g₂` with `g₁ = b₀/(b₀ + 5)`, `g₂ = 3b₀/(3b₀ − 10)`
(`nlinarith`), and then two linear inequalities in `x, y`: below the tangent of `y = x/(1 + g₁x)` at the slab's
midpoint in `x`, above the chord of `y = x/(1 + g₂x)` over the slab (`recip_lin`, `nlinarith`). These are the
polygon hypotheses `d7`, `d8` of the trees.

**Width trees.** For `d ≥ 2c` a decision tree in `x, y` (rational linear `le_total` splits) ends in pair cells
`pair_recip j k`: `max(1, (5j+1)x, (5k+1)y) + y ≤ min(4, (5j+4)x, (5k+4)y)`. `widthWB`: 3 leaves; `widthWA`: 74
leaves.

**Reproduction.** `python3 order5_c_build_v1.py <Spec dir> <out dir>` regenerates the six generated modules
and the tree data (`order5_c_tree_<D>_v1.json`, `order5_c_width_<D>_v1.json`); `order5_c_band_v1.py` the band
lemmas. HiGHS float LP proposes which branches are empty and which cell fits; Lean re-proves every
consequence with `linarith`, so a wrong proposal fails the build. The scripts are not part of the proof.
Regenerating into a fresh directory reproduces the six modules, the nine tree files and the summary `order5_c_build_v1.out` byte for byte.

## 3. Rule 10

**The width tree's tight point.** (i) At `b = 51/16`, `c = 17/4` the best pair cell has length exactly `1/c`:
cells `(1, 1)`, `(1, 2)`, `(2, 3)` have lengths `9y − 6x`, `9x − 11y`, `4 − 16y`, each `4/17 = 1/c` [T exact].
(ii) Cell `(1, 1)` keeps length `≥ 1/c` exactly when `c ≤ 4b/3` (`3x ≤ 4y`); cell `(1, 2)` exactly when
`c ≥ 4b/3` (`9x ≥ 12y`): the two change over on the line `3x = 4y` through the point [P]. Axis bisection does
not place a split on that line, so the first generator did not terminate there. (iii) Same mechanism (pair
width); the generator now splits along the violated inequality of the best cell, and the leaves are tight at
the point, checked by `linarith` on closed inequalities.

**Walls.** The A–D note's C trees keep full-dimensional chambers and extend the time bound to walls by a
closedness argument (its C3). Here walls are branches: a reading exactly at a zone edge is not in the way
(`inWay` is strict), and the `≤` side of each split carries it. No closedness argument is used. A tie between
two largest exits is the `le_total` overlap; the move is the same on both sides.

## 4. Against the C note

- The note's dispatch (`c ≤ 13` box; separated, seven-cycle, balanced-cone; four narrow slabs to `c = 44`;
  near-adjacent and medium-gap above) is not reproduced. Here the analytic lemmas are E1064's (`separated`,
  `middle`, `high_speed`), the threshold is `b = 40`, and the actual-cascade trees cover the polygons `middle`
  leaves for `4 ≤ b ≤ 40` plus two boxes at low speed. State counts (1,850 here, 4,878 in the note) are over
  different domains and are not comparable.
- The note's width branch uses A4's 75 pair polygons; here `widthWA`, `widthWB` (77 leaves), built here.
- As in the note, the actual-map trees cover the compact residual only. The analytic and width branches give a
  clear instant, and the landing follows from the first-event lemma; on those branches the landing's word is
  not computed.
- Route C shares `separated`, `middle`, `high_speed` with route B; it does not use `certA`, `certB` or
  `first_window_sorted` (closure check, §1).

## 5. Open

- The relay corollary (finite overlapping chain of types along a deformation): not formalised.
- The landing's word on the analytic and width branches: not computed.
- Order eight: not reached; RULES v6 rule 3 applies.
