> **Superseded by `DYADIC_ORDER8_NBHD_v2.md` (2026-12-12). Retained unchanged below as the record.**

# Order eight, dyadic families: real neighbourhoods (v1)

2026-12-12. First file of a separate order-eight dyadic series (the earlier dyadic sections are §22–§24 of
`ORDER5_DISPLACEMENT_v11–v13.md`; see `docs/n8/MECHANISM_MAP_v6_ADDENDUM_E1038_E1057_v1.md` §5). Owner, chat
2026-12-12: *"Real neighbourhoods Lean"* (addendum §4 item 1). Log E1058.

## 1. Statement [L]

Module `LonelyRunner/LonelyRunner/LRC/Spec/DyadicNbhdN.lean` (nested repo, commit `bfde9407`; `DyadicScaleN.lean`
commit `47818102` exposes the witnesses). Namespace `LRC.SpecN.DyadicNbhd`.

- `strict_of_clr`: integer reading `K`, odd `u`, `Clr k K u` (clear at `u/2^(k+3)`), and the valuation of `K` not
  exactly `k`: `1/8 < circDist (K · u/2^(k+3))`.
- `four_high_strict`, `layered_strict`: the two families of `DyadicScaleN`, with the extra hypothesis that no reading
  has valuation exactly `k`: one `θ > 0` at which every reading is **strictly** clear. They use `four_high_clr` /
  `layered_clr`, the existing proofs with the odd numerator returned (statements of `four_high` and `layered`
  unchanged).
- `nbhd_of_strict_readings`: `v = c·w`, `c > 0`, `w : Fin 8 → ℤ`; if the readings `w i − w k` (`i ≠ k`) are strictly
  clear at one `θ > 0`, then `∀ᶠ v' in 𝓝 v, LonelyForSubject v' k`. Proof: `lonely_nbhd_of_strict` (E1052) at
  `θ/c`, pulled back along the continuous map `v' ↦ (v' i − v' k)_{i ≠ k}`.
- `four_high_nbhd`, `layered_nbhd`: subject `k` of `v = c·w` (`w` injective), the family's hypotheses on
  `w i − w k`, and no `w i − w k` of 2-adic valuation exactly `e`: every **real** arrangement in a neighbourhood of
  `v` has subject `k` lonely. Nothing is assumed about the nearby arrangements (not injectivity, not positivity).
- `four_high_nbhd_arrives`, `layered_nbhd_arrives`: in the same neighbourhood, every injective arrangement has
  `DoorArrives v' k` (via `doorArrives_iff`).

Gate (2026-12-12): `lake build LonelyRunner.LRC.Spec.DyadicNbhdN` succeeds (2,556 jobs); `#print axioms` on
`strict_of_clr`, `four_high_nbhd`, `layered_nbhd`, `four_high_nbhd_arrives`, `layered_nbhd_arrives`, `four_high`,
`layered` gives `[propext, Classical.choice, Quot.sound]` (`experiments/n8/lower/dyadic_nbhd_axioms_v1.out`). No
`sorry`, `admit` or `native_decide`.

## 2. Why the hypothesis "none at valuation exactly `e`" [P, in Lean as `strict_of_clr`]

At scale `2^e` the residue of `uK` mod `2^(e+3)` is in `[2^e, 7·2^e]` when clear. The edges `2^e` and `7·2^e` are odd
multiples of `2^e`. A reading of valuation `≥ e+1` has residue divisible by `2^(e+1)`; a reading of valuation `< e` has
residue not divisible by `2^e` (`u` odd). Only a reading of valuation exactly `e` can sit on an edge. E1057's census
(1..24) found 968,631 multisets with a reading at valuation `k` and no strictly clear odd numerator at the top scale,
so for those the top-scale dyadic instant gives no strict witness; whether another instant does is the wall question
of §5.

## 3. In the framework's objects

The isolation at the dyadic class instant `u/2^(e+3)` (one of the four φ(8) classes read across `2^e` laps) is
interior when no reading sits at valuation `e`, so it is not a wall, and D2's "a deviation does not destroy the
isolation" holds for **real** deviations of every speed around these commensurable arrangements. This is the first
statement of the dyadic line that reaches irrational speed ratios. It gives no radius, says nothing about where the
nearby cascade lands, and does not cover the wall cases.

## 4. Scope and an example [T exact]

`dyadic_nbhd_scope_v1_N24.out`: of 2,000,508 primitive multisets of seven readings in `1..24`, 1,339,505 meet
`four_high` at the top scale `k = v − 2`, and 43,582 of those have no reading at valuation `k`. Restricted to
multisets realisable as the readings of one subject of an injective arrangement (each value at most twice, as `±x`):
1,603,972; 1,040,059; 23,806. (The earlier censuses, E1055 and E1057, count all multisets; this restriction applies to
them too.)

Example (`dyadic_nbhd_example_v1.out`): speeds `(1,5,8,9,10,12,13,17)`, subject speed 9, readings
`−8,−4,−1,1,3,4,8` (top valuation 3, `e = 1`, low readings `−1,1,3`, none of valuation 1). At `t = u/16` for
`u = 3, 7, 9, 13` every reading is strictly clear; at `u = 7` and `u = 9` the least distance is `1/4`. For this example
a radius follows [P]: moving every speed by less than `δ` moves each reading by less than `2δ` and its phase at
`t = 7/16` by less than `7δ/8`, so `δ ≤ 1/7` keeps the margin `1/8` and subject 9 lonely at `t = 7/16`.

## 5. Open

- A radius in Lean (the lemma gives `∀ᶠ`).
- The wall cases (a reading at valuation `e`): whether a strict lonely interval lies beside the dyadic instant.
- The nearby cascade's landing (only arrival is given).
