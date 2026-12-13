# Order six: plan for global isolation, the cascade's type reduction, and a proof of each type (v1)

**Superseded by `ORDER6_PLAN_v2.md` (E1068, 2026-12-13).**

2026-12-13. Log E1067. Owner, chat 2026-12-13: *"We want a proof of global isolation, cascade reduction of
arrangement type and proof of each type for this order"*; *"no need to push anything until we prove it"*.
Order-six model under RULES v6 rule 3, not an order-eight step. Follows `ORDER6_DISPLACEMENT_v1.md` (E1066).

Readings `1 ≤ b ≤ c ≤ d ≤ e` in units of the slowest; reciprocal coordinates `x = 1/b`, `y = 1/c`,
`z = 1/d`, `u = 1/e`; `R = 6t`. A reading `q` is clear at `R` when `6k + 1 ≤ qR ≤ 6k + 5`.

## 1. The three targets, stated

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

- [L] `OrderSixLiftN.lean` (E1066): `Landed6`, `landed6_of_clear` (a clear instant in `[1, 5)` gives the
  landing at the first lonely time); `six_high_fast` (cone `e ≥ 5d`), `six_near_ap` (box around the AP).
  These give existence and the landing, not the word.
- [L] `OrderSixActualN.lean` (new): the one-move engine for five readings, the order-six counterpart of
  `OrderFiveActualN`: `clr`, `blk`, `St`, `Hit`, `step`, `fix`, `Lands B x y z u R`.
- [L] `OrderSixActB1_2N.lean` (new, generated pilot): `treeB1_2 : Lands 11 x y z u 1` on `1 ≤ b ≤ 2`, each
  reading at most twice the previous. 78 states, 72 fixed leaves, 33 move words, longest 10. `lake env lean`:
  no errors, 46 s. `#print axioms` on `step`, `fix`, `lands_of_move`, `lands_of_fixed`, `treeB1_2`:
  `[propext, Classical.choice, Quot.sound]` (`routeC/order6_c_axioms_v1.out`). Generator: `experiments/n8/lower/order6/routeC/order6_c_gen_v1.py` and
  `order6_c_build_v1.py`, adapted from the order-five generator (`5 → 6`, four coordinates).
- [T exact] The colleague's first-wall note ("Order-six AP first-wall cascade split", relayed 2026-12-13):
  prefix `1 → 7/e → 7/d`, the wall `7c = 5d`, and the table at `7/c` (walls `7b = 5c`, `7e = 11c`, priority
  `7/b > 13/e`) hold at all 5,832 points of a rational grid of its box with `e > 5`
  (`order6_first_wall_v1.out`); its three example traces are reproduced. Grid points only. No tree has
  been built on the note's box (two of its traces have `b > 2`), so its walls are not yet compared with tree
  chambers.

## 3. Dispatch: where each input goes

| region | branch | gives |
|---|---|---|
| `e ≥ 5d` | `six_high_fast` [L] | existence, landing below `5`; word not computed |
| compact boxes in `b` with bounded consecutive ratios | actual-cascade trees (generated) | the word, each type proved |
| a ratio between consecutive readings large | width lemmas (to build; order-five `separated`, `widthWA/WB`) | existence |
| `b ≥ B`, ratios bounded | high-speed branch (to build) | existence; the word is open |

Measured tree sizes (consecutive ratio `≤ 2`, `order6_survey_*_v1.out`): `b ∈ [1, 2]` 78 states,
`[2, 4]` 2,653, `[4, 8]` 10,117: factors of about 34 and 3.8 over the two doublings. Three boxes do not give a growth law;
they show the count rising with `b`, and the trees are not planned to reach `b → ∞`. A high-speed branch is
needed, as at order five (`b ≥ 40`).

## 4. The high-speed branch: what the samples show and a reduction to test

[OBS] Exact cascade samples, 3,000 inputs per row, consecutive ratios to `b` in `[1, 2]`
(`order6_highspeed_sample_v1.out`): `b ∈ [4, 8]`: max landing `3.01`, at most 8 moves, 54 words; `[8, 16]`: `2.06`,
10, 124; `[16, 32]`: `1.52`, 8, 124; `[40, 80]`: `1.25`, 13, 128; `[100, 200]`: `1.10`, 10, 127. The slowest
reading set no move. In these five samples the largest landing falls with `b` and the word count stays between
124 and 128 from `b = 8` up; that is all they show.

[OBS] Clusters (`order6_cluster_probe_v1.out`): readings `b, b + δ₁, b + δ₂, b + δ₃`, `b ≈ 1000`, `δ ∈ [0, 10]`, and
`b ≈ 100`, `δ ∈ [0, 3]`: 3,000 each, every input has a clear instant in `[1, 5)`; worst `1.27`.

[OBS] Common pieces (`order6_triple_piece_probe_v1.out`): `b ∈ [50, 100]` (4,000 inputs) and
`[200, 400]` (2,000), `c = b + δ₁`, `d = c + δ₂`, `δ ∈ [0, 8]`: `{1, b, c, d}` lacks a common clear interval of
length `2/d` in `[1, 5]` in 9 and 2 inputs, each listed exactly in the output; in all of them
`53/74 ≤ δ₁ ≤ 21/17` and `47/73 ≤ δ₂ ≤ 118/87` (about `0.72` to `1.24` and `0.64` to `1.36`), and the longest
common piece runs from about `1.838/d` (four decimals in the output) to below `2/d`. Where such an interval exists, `e ≥ d` has a clear instant in it
(`exists_clear_before_six`). These 11 inputs are failures of that sufficient condition, not of isolation (`e`
is not sampled). Rule 10: (i) both differences lie near `1`; (ii) what forces the shortfall, and (iii) whether
it is one mechanism, are not understood.

Reduction to test [conjecture]. For large `b`, put `R = 1 + s/b`. Over `s = O(1)` the phase `qR` of reading
`q = ρb` moves at rate `ρ`, starting from `q mod 6`. So near `R = 1` the cascade follows four phases with
rates `ρ ∈ [1, 5)` and arbitrary starting values, threshold `1/6`. All four readings are clear exactly when
the four phases `bR, cR, dR, eR` (mod 6) lie in `[1, 5]`; since `bR` turns fast, a small change of `R` rotates
all four together, and what is needed is an `R ∈ [1, 5]` at which the four phases leave a circular gap
`≥ 2` (open zones), with room for the rotation. In a cluster `c = b + δ₁`, `d = b + δ₂`, `e = b + δ₃` the
gaps change only through the differences `δᵢR`, which move slowly; the condition is then a question about
the three differences, one level down. Whether this reduction can be made exact for `b ≥ B` with explicit `B`, and whether it names the
cascade's word, is the first open step.

## 5. Steps, in order

1. Trees for `b ≤ 8`, consecutive ratio `≤ 2` (three boxes, split into Lean modules of a few hundred states).
   Check the build time per module.
2. Width lemmas for large consecutive ratios: an order-six `clear_piece` and the chain `1 → b → c → d → e`
   with pieces of length `ℓ ≤ 4/q`; then decision trees with triple cells where the chain falls short.
3. The high-speed branch (§4): make the reduction exact, find `B`, prove existence there; then decide whether
   the word is computable there.
4. Assemble the dispatch; `ExistenceAtN 6` and `LonelyRunnerAtN 6` from the cascade, with a dependency
   closure that excludes the BHK route (`OrderSixWholeN`, `RealSixN`) and order-five route B.
5. Types: list the words by branch, with the chamber count per word.

## 6. Not done

- No branch beyond the pilot tree, the lift cone and the near-AP box is in Lean.
- The landing bound `R < 11` is unproved in general.
- The word on the lift cone and the near-AP box is not computed (existence only).
- The 11 common-piece exceptions of §4: (ii) and (iii) not understood; next step for the high-speed branch.
