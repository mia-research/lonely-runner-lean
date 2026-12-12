> **Superseded by `DYADIC_ORDER8_NBHD_v3.md` (2026-12-12). Retained unchanged below as the record.**

# Order eight, dyadic families: real neighbourhoods, cap, radius, landing, walls (v2)

2026-12-12. First file of a separate order-eight dyadic series (the earlier dyadic sections are §22–§24 of
`ORDER5_DISPLACEMENT_v11–v13.md`; see `docs/n8/MECHANISM_MAP_v6_ADDENDUM_E1038_E1057_v1.md` §5). Owner, chat
2026-12-12: *"Real neighbourhoods Lean"* (addendum §4 item 1), log E1058 (§1–§5); then *"Yes study the wall cases, then
the cascade cap and then"* the three open items of v1 §5, log E1059 (§6–§9). v1 is retained as the record.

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

## 5. Open at v1, now addressed

The three items of v1 §5 (radius, wall cases, nearby landing) are §6–§9 below.

## 6. The cascade cap and an explicit radius [L]

Modules `LRC/Spec/DyadicCapN.lean` (commit `9770c4e0`) and `LRC/Spec/DyadicRadiusN.lean` (commit `6ff0679b`), produced by an
`n8-worker` subagent and checked by the lead: `lake build LonelyRunner.LRC.Spec.DyadicCapN LonelyRunner.LRC.Spec.DyadicRadiusN`
succeeds (2,559 jobs), no `sorry`/`admit`/`native_decide`, `#print axioms` standard three on the seven top theorems
(`experiments/n8/lower/dyadic_cap_radius_axioms_lead_v1.out`; the producer's full list of 25 in
`dyadic_cap_radius_REPORT_v1.md`, where `clr_emod` uses `[propext]` and `odd_emod` `[propext, Quot.sound]`).

- `LandsBy v k θ`: every iterate of `move 8 (diffSet v k)` from `firstReading v k` is `≤ θ`, and some iterate is a fixed point,
  positive, lonely, `≤ θ`, and `≤` every positive lonely instant (the first isolation).
- `landsBy_of_lonelyAt` (general, any injective `v`, any subject): lonely at `θ > 0` ⇒ `LandsBy v k θ`. The connection uses
  `firstReading_eq` (`firstReading v k = 1/(8 · leastDisp v k)`), then `bound_le_of_lonely`, `iterate_le_of_lonely`,
  `exists_fixed_of_lonely`, `first_isolation_of_fixed`.
- `four_high_cap`, `layered_cap`: for `v = c·w` in the family, some odd `u > 0` with every reading clear and
  `LandsBy v k (u/(2^(e+3) c))`: **the cascade lands at or before the dyadic instant**.
- `four_high_nbhd_cap`, `layered_nbhd_cap` (adding: none at valuation `e`): one odd `u` and a neighbourhood of `v` in which every
  injective `v'` lands at or before `u/(2^(e+3) c)`.
- `four_high_radius`, `layered_radius` (none at valuation `e`): some odd `u` with `0 < u < 2^(e+3)` such that every real `v'` with
  `|v' i − v i| ≤ c/(2u)` for all `i` (in particular `≤ c/2^(e+4)`) has subject `k` lonely at `θ' = u/(2^(e+3) c)`; every
  injective `v'` with `|v' i − v i| ≤ c/2^(e+4)` for all `i` lands at or before `θ'` (the `LandsBy` conjunct is stated on this
  smaller box only); and `θ' < 1/c`. Margin: at a strict numerator the residue is an integer strictly
  inside `(2^e, 7·2^e)`, so the distance is at least `1/8 + 1/2^(e+3)` (`margin_of_strict`); each reading moves by at most
  `2·c/(2u)`, its phase at `θ'` by at most `1/2^(e+3)`.
- The producer corrected one phrase of the brief's derivation: the phase moves by `2δθ'`, which is `≤ 2δ/c` only after `u` is
  reduced below `2^(e+3)` (`reduce_numerator`).

Scope: one subject; `v = c·w` with `w` integer injective, and the `v'` in the box around it; the landing is bounded above, not
located; `u` is the one the family proofs produce (reduced), not the least clear numerator; the radius is not claimed optimal
(the example of §4 has the [P] radius `1/7` against the Lean radius `c/2^(e+4) = 1/32`).

## 7. Where the nearby cascade lands [P; T exact]

Domain: injective `v : Fin 8 → ℝ`, one subject `k`, lonely for `k` at some positive instant. `L(v)` is the landing (the first
positive lonely instant, `first_isolation_of_fixed`) and `R(v)` the right end of the lonely component containing it. Statements
about `v'` near `v` assume nothing of `v'`: they say where `v'` has no lonely instant, or (where named) where it has one.

- [P] **`L` is lower semicontinuous**: for every `ε > 0`, every `v'` near `v` has no lonely instant for `k` in `(0, L(v) − ε]`. `g(v,t) = min_{i≠k} circDist((v_i − v_k) t) − 1/8` is jointly continuous. On
  `(0, 1/(8m))` (`m` the least reading) the least reading is blocked, uniformly for `v'` near `v`; on the compact
  `[1/(8m) − δ, L − ε]`, `g(v,·) ≤ −η < 0`, so `g(v',·) < 0` there for `v'` near `v`. Hence any landing of `v'` is `> L(v) − ε`.
- [P] **`L` is continuous at `v` iff `R(v) > L(v)`.** If `R > L`, interior points of `[L, R]` are strictly clear (a reading at
  exactly `1/8` is blocked on one side, which would cut the component), so `g(v,t) > 0` at some `t < L + ε`, which persists:
  `v'` has a lonely instant before `L + ε`, so its landing is in `(L − ε, L + ε)`. If `R = L`, `L` is an isolated lonely point: one reading leaves its block there (`(8j+1)/(8K)`) and another
  enters one (`(8j'−1)/(8K')`), so `K'(8j+1) = K(8j'−1)`; raising the entering reading by `η > 0` (and nothing else) leaves `v'` with no
  lonely instant in a neighbourhood of `L` (the exiting reading is blocked just before `L`, the entering one at and just after
  `L`); so if `v'` is lonely at all its landing is not near `L`. That `v'` is lonely is not assumed here: for the 228 family
  members below it follows from §6 (the dyadic instant is strictly clear), for the controls it is the computed outcome.
- [T exact] (`experiments/n8/lower/nbhd_landing_v1_N{20,24}.out`; script `nbhd_landing_v1.py`; the 1..7 control lands at the
  isolated point `1/8` after a bug fix in the right-end computation, recorded in the script). Realisable primitive multisets in
  `1..24` with the hypotheses of `four_high_nbhd`: 23,578 land in a component of positive width, 228 at an isolated point;
  all 23,806 land strictly before the first clear dyadic instant at scale `k`. In `1..20`: 4,170 and 0. All realisable
  multisets in `1..24`: 1,426,264 and 177,708.
- Rule 10, the 228 (`nbhd_landing_isolated_v1_N24.out`): (i) the landing is one reading's exit and another's entry; three
  pairs, (exit 3, entry 21) at `1/24` (157; the start `1/(8·3)` with `21 = 7·3` entering), (20, 12) at `5/32` (61), (12, 20)
  at `3/32` (10); (ii) forced by `K'(8j+1) = K(8j'−1)` (checked in all 228); (iii) same mechanism as every isolated landing
  (by §7's second item it is the only way a landing is isolated). In all 228 the dyadic instant is strictly clear, so by §6 [L]
  every injective `v'` in a box around `c·w` lands by `θ'`; by the second item [P] it does not land near `L` when the entering
  reading is raised. None of the 228 was run in the perturbation check below.
- [T exact, floats printed from exact Fractions] (`nbhd_landing_perturb_v1.out`, seeded): three family members with positive
  width: the largest move over 200 seeded perturbations per member is at most `1.8·10⁻⁵` (`ε = 10⁻³`) and `1.8·10⁻⁸`
  (`ε = 10⁻⁶`); this is a sample, not a bound over the box; the controls with isolated landings move by about
  `0.5` (1..7; printed `5.001e-01` at `ε = 10⁻³`, `5.000e-01` at `10⁻⁶`), about `0.036` and about `0.017`, at both `ε`.

## 8. The wall cases [T exact; P]

Producer report `experiments/n8/lower/walls/WALLS_REPORT_v1.md` (`n8-worker`, exact, not Lean; scripts `walls_census_v2.py`,
`walls_exceptions_v1.py`, outputs `_N20`, `_N24`; `walls_census_v1` retained as the record of a reused helper that returned only the
right part of a component). W = some odd `u` clear at the top scale, none strictly clear.

- [P] At a clear `u`, a valuation-`k` reading with odd part `≡ u (mod 8)` sits at `2^k` (clear to the right), with odd part
  `≡ −u` at `7·2^k` (clear to the left). The component at `u/M` is one-sided right, one-sided left, or the single point
  `{u/M}` when both edges are held. [T exact] 0 failures on every clear `u` of W, `N = 20, 24`.
- [T exact] Members of W with a positive-width component at some clear top-scale `u` (so a strictly clear instant, so
  `lonely_nbhd_of_strict` applies there): `N = 24` realisable 718,424 of 808,799; all multisets 871,366 of 968,631.
- [T exact] Of the 97,265 (all multisets, `N = 24`) whose clear top-scale instants are all points: 79,901 have a strictly clear
  odd numerator at scale `k+1` or `k+2`; all but three have a positive-width lonely component somewhere in `(0, 1]`.
- Rule 10, R10-1: the three are `(1,2,3,4,5,6,7)`, `(1,2,3,4,5,7,12)`, `(1,4,5,6,7,11,13)` (all realisable, both `N`). Lonely set
  in `(0,1]` exactly `{1/8, 3/8, 5/8, 7/8}` (checked independently by the lead, `walls_exceptions_check_v1.out`, with the
  control `(1,2,3,4,5,6,8)` giving six intervals). (i) `k = 0`, all four odd classes mod 8 present, so each `u/8` is held from
  both sides; (ii) the gaps between the points are covered by chains of blocks (listed in the report); (iii) same mechanism at
  the four points; **why exactly these three: not understood**. For these readings no strictly clear instant exists in
  `(0,1]`, so neither `lonely_nbhd_of_strict` nor §6 gives them any neighbourhood. The first is the AP's subject reading set
  (end runner of `1..8`).
- R10-2 (members of W whose clear top-scale instants are all points and whose cascade landing is a single point, `N = 24`,
  all multisets: 40,162; realisable 37,452): at `t = u/(8R)` in lowest terms the left edge is held by
  readings `R·o`, `o ≡ u (mod 8)`, the right by `R·o`, `o ≡ −u` [P, 0 failures]; same mechanism as §7. Why the cascade's last
  exit lands on a wall point in the 1,780 landings after at least one move: **not understood**.
- R10-3: the 17,364 with no strict numerator at `k+1` or `k+2` still have a positive-width component elsewhere; where it sits:
  **not understood** [OBS].

## 9. Open

- The three point-only reading sets of §8 R10-1 and why they are exactly these; whether they are the only such sets beyond `N = 24`.
- R10-2's 1,780 moved landings on wall points; R10-3's location of the positive-width component.
- A Lean form of §7 (lower semicontinuity of the landing; continuity iff positive width).
- Where in `[L(v) − ε, θ']` a nearby landing falls when `L(v)` is isolated (the 228).
