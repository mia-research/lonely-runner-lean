# Mechanism map v6 — addendum: the Lean of 2026-12-12 placed against §0.5 (E1038–E1057), v1

2026-12-12. **DRAFT addendum, not a new map version.** `MECHANISM_MAP_v6.md` is unchanged and remains the map; its fold
ends at E1020. This file places the Lean results of E1038–E1056 against the clauses of v6 §0.5 and §13, and records
what follows from them. If it is folded into a v7, the compile-diff gate applies then. Owner, chat 2026-12-12: *"we've
done a bit of lean work. Lets take a pause, make sure we are integrating it correctly into our view and lets think if
there are other opportunities that fall out of this."* Log entry: E1057.

## 1. Why this addendum exists

Every Consequence line from E1038 to E1055 ends "the order-eight description (§0.5) is unchanged". For E1038–E1049
(orders three to five) that is correct, with the reason given in E1038: lower orders model the mechanism, and under
RULES v6 rule 3 they are not proof steps for order eight. From E1051 on, the entries proved statements **at order
eight** (at every order `n`, or at `n = 8` specifically). Those statements bear on D1, D2, D3 and D13, and the
"unchanged" lines did not say why they leave the clauses unchanged. §2 gives the placement; the log entries themselves
are not edited (append-only).

## 2. Inventory and placement

Gate for this addendum, run 2026-12-12: `lake build LonelyRunner.LRC.Spec.DyadicSubjectN
LonelyRunner.LRC.Spec.UnitResidueNbhdN` builds (2,555 jobs); `#print axioms` on `four_high_arrives`, `layered_arrives`,
`exists_int_scale_injective`, `four_high`, `layered`, `lift_cluster`, `grid_nbhd_all` and `lonely_nbhd_of_strict` gives
`[propext, Classical.choice, Quot.sound]` for each. All four modules import only committed files (`OrderFourWordsN`,
`Doors`); commits in the nested repo: `e57f3d22`, `2b0e7a71` (walls), `9ffe81d1`, `c41c7567` (neighbourhoods),
`81faa492` (dyadic scale), `e62f44bc` (subject bridge).

| Lean (module) | Statement, scope as proved | Clause | What it changes |
|---|---|---|---|
| `UnitResidueWallsN.grid_global` (E1051) | any `n ≥ 2`, integer speeds pairwise distinct mod `n`: every pair is at distance `≥ 1/n` at `t = u/n` for **every** `u` coprime to `n` | D1 | D1 names the class-1 instant; this gives all `φ(n)` classes, at `n = 8` all four of `1/8, 3/8, 5/8, 7/8`, for every grid, [L]. |
| `UnitResidueWallsN.exists_lonely_iff_entry` (E1051) | any order `n ≥ 2`, positive integer readings `K : ι → ℤ`, `0 < K j`: lonely somewhere iff some lower-edge entry instant passes | D3 / D13 | The any-order form of the place statement; it agrees with E754's "least class-1 instant good in its own view" (cited, not re-derived). |
| `UnitResidueNbhdN.lonely_nbhd_of_strict` (E1052) | any finite family of real readings, any `n`: strictly clear at `θ` ⇒ clear at `θ` for every family in a neighbourhood | D2 | **Covering-free persistence.** E626's persistence half rested on the PROVISIONAL covering step `cover_general`. A lonely component of positive width contains an instant where every reading is strictly clear (each `circDist(dθ)` is piecewise linear with nonzero slope, so it equals `1/n` at finitely many `θ` in a bounded interval) [P]; this lemma then gives persistence with no covering step. The other half of E626 (which exit carries the isolation) is not given. |
| `UnitResidueNbhdN.grid_nbhd_all` (E1052) | any `n ≥ 3`, integer grid with speeds distinct mod `n`: one real neighbourhood in which **every** subject is lonely | D2 | D2's "a deviation does not destroy isolation", near every grid at every order, [L]. The neighbourhood has no stated radius; `ap_nbhd_lands_8` (E566–E570, AP only, relative radius `1/16`, with the landing) stays the quantitative statement at the AP. |
| `DyadicScaleN.clr_middle`, `card_blocked_le` (E1053) | integer readings, odd numerators `u/2^(k+3)`: valuations `k..k+2` clear at every odd `u`; valuation `≥ k+3` blocked at every odd `u`; a reading of valuation `< k` blocked at at most a quarter of them | D1, D2 | D1's φ(8) law at dyadic scale `2^k`: the four classes read across `2^k` laps. `isolatedAt_eighth_mod8` (E785) is the case `k = 0`. In D2's words: the readings in the top window are the grid; a low reading is the deviation, and each removes at most a quarter of the class instants. |
| `DyadicScaleN.four_high`, `layered`; `DyadicSubjectN.four_high_subject`, `layered_subject`, `four_high_arrives`, `layered_arrives` (E1053–E1054) | `v = c·w`, `c > 0`, `w : Fin 8 → ℤ` injective (so every rational injective arrangement, by `exists_int_scale_injective`); valuation hypotheses on `w i − w k`: `LonelyForSubject v k` and `DoorArrives v k` | D2, D3, D13 | Existence and arrival for two valuation families of commensurable arrangements, base-free (no AP base, D13's sense). The isolation is placed at a dyadic class instant by the proof (the Lean conclusion is `∃ θ > 0`; the odd-numerator form is [P]). With `first_isolation_of_fixed` (Iteration.lean:213) the cascade's landing is at or before that instant [P; composition not stated in Lean]. |

**What none of these does.** None derives the cascade's landing as the displacement of the AP/grid isolation (the
E925/E1021 distinction, map §13.3). The dyadic theorems say **where an isolation is** for their families (a dyadic class
instant); the census of E1055 shows the landing is often earlier. They are not routes in §13: no slot of `band_tail6`
or `GlobalTail` is discharged. Irrational speed ratios are outside the dyadic theorems; the only real-speed statements
are the neighbourhoods (§3 item 1 below).

**Lower orders (E1038–E1050).** Orders three, four and five in the displacement frame (`OrderThreePlaceN`,
`OrderFourWordsN`, `OrderFourPlaceN`, `OrderFourRegionsN`, `OrderFivePlaceN`, `OrderFiveWindowN`). They model D3
(handover from faster to slower readings, words, slow window) and are recorded as models, not as order-eight steps
(rule 3). `five_first_isolation` uses `existenceAtN_five` (E1043); the later order-five results avoid it (E1044).

**Earlier order-eight Lean on the same ground (found while placing; amendment 2 of E1057).**
`LRC.OrderEightOneMultipleNative.lonely_of_not_dvd32` (`LRC/Spec/OrderEightOneMultipleNativeN.lean`, October; builds,
standard three axioms, 2026-12-12): every set of at most seven natural disparities with **exactly one** multiple of 8,
that one not a multiple of 32, has a positive eighth-clear time. In dyadic terms: one reading of valuation 3 or 4, six of
valuation at most 2, so top scale `k = 1` or `2`, with **no limit on the low readings**. The theorem is stated on a `Finset ℕ` of
disparities; passing from one subject's signed integer readings to that set (absolute values, equal values collapsing,
`circDist` symmetric under sign) is [P], not Lean. So it covers, [L] on the disparity set and [P] from the readings, the
part of E1055's residual class with exactly one reading divisible by 8 and that reading not divisible by 32; E1055's
complete check (no reading divisible by 32, any number of multiples of 8) is wider but is a search. The module's
dependencies are among the 84 files named `OrderEightOneMultiple*.lean` (not every one of them is imported; the exact
dependency count is not computed here); none of the 84 uses `native_decide`, `sorry` or `admit`. They are **untracked** in
the nested repo, and the map does not cite them. Lower-order models: `lake build ...OrderFiveWindowN` builds the order-four and
order-five modules, which the two-target gate above does not reach.

## 3. Checks run for this addendum [T exact]

- **All four classes are needed at order eight** (`experiments/n8/lower/dyadic_class_and_strict_v1_N24.out`): among
  primitive multisets of seven readings in `1..24` with a clear odd numerator at the top scale `k = v − 2`, 1,519,831
  have both mirror pairs `{1,7}` and `{3,5}` available, 220,788 only `{1,7}`, and **216,094 only `{3,5}`**. A route
  fixed on class 1 would miss the last group. This is the external note *Which global isolation does each order-five
  path reference* (2026-12-12) checked at order eight on integer readings.
- **When the dyadic witness is strict** (same file): if no reading has valuation exactly `k`, every clear odd numerator
  is strictly clear [P: valuations `k+1`, `k+2` sit at `2·2^k`, `6·2^k` or `4·2^k`, and a low reading's residue is not
  divisible by `2^k`]; 0 violations in 330,088 cases. With a reading at valuation `k`, 968,631 cases have witnesses and
  **none strict** (the reading sits on `2^k` or `7·2^k`), against 657,994 with a strict one.
- **The external four-low claim** (*Complete four-low tiling obstruction at two scales*): four readings of valuation
  `< k` never block every odd numerator at both scale `2^k` and `2^(k+1)` — exhaustive over residues for every
  `k ≤ 7`, no exception; the quartets covering one scale number 8, 24, 32, 40, 48, 56, 64 for `k = 1..7`
  (`four_low_two_scale_v1_k7.out`). Its seven-reading corollary (exactly four low, none at valuation `k`) holds on all
  603,909 such primitive multisets in `1..36`, one doubling at most; with a reading at valuation `k`, 13,158 need two
  (`four_low_corollary_census_v1_N36.out`). Not in Lean; the external note's own proof is not checked here.
  Rule 10 for the 13,158: (i) feature: four low readings and at least one reading of valuation exactly `k`; (ii) what
  forces the second doubling: at scale `2^(k+1)` the readings of valuation `≥ k+1` lie in that scale's top window and
  are clear, so every gap the quartet leaves there is blocked by a reading of valuation `k` [P, given the four-low
  claim]; this is the limit the external note states, with its example `(1,2,3,4,5,7,8)`; (iii) what produces the
  witness at `2^(k+2)` is not examined: unresolved.

## 4. Opportunities that follow (status as of this addendum)

1. **Real neighbourhoods of the dyadic families** [L since E1058: `DyadicNbhdN.four_high_nbhd`, `layered_nbhd`; cap and radius E1059: `DyadicCapN`, `DyadicRadiusN`; landing continuity E1060: `LandingContinuityN`; note `docs/n8/lower/DYADIC_ORDER8_NBHD_v3.md`]. For a subject in `four_high` or
   `layered` with no reading at valuation exactly `e` (the top-window index), the witness is strict (§3), so
   `lonely_nbhd_of_strict` gives: every **real** arrangement near `c·w` is lonely for that subject. This is the first
   statement of the dyadic line that reaches irrational speeds. It does not reach the 968,631-type cases, where the
   witness is a wall.
2. **The cascade cap on the families** [P; Lean composition]. `four_high_arrives` with `first_isolation_of_fixed`: the
   landing is at or before the dyadic instant, i.e. `R* ≤ 8·d_min·u/2^(e+3)` with readings in `w`'s units. A
   speed-defined bound, not a route.
3. **Positive width ⇒ persistence, covering-free** [P; Lean small]. §2's argument as one theorem on `LonelyForSubject`
   would replace E626's PROVISIONAL covering step for the persistence half.
4. **A third Lean family: four low readings, one doubling** [T exact, complete for `k ≤ 7`; external proof unchecked].
   Needs a proof of the quartet classification (the counts `8(k+1)` for `k ≥ 2` suggest the shapes); covers the
   20,458 census cases at `N = 36` that need exactly one doubling.
5. **Walls among dyadic witnesses** (the 968,631 cases with no strict witness): whether a strict lonely interval lies
   next to the wall instant is the D9 question (walls as the invariant) asked on a family where the wall is named. Not
   examined.
6. **The second doubling** (the 13,158 of §3): what produces the witness at `2^(k+2)` once a valuation-`k` reading
   closes the quartet's gaps. Unresolved.
7. **The residual class past valuation 4** (E1055): the complete check stops at `KMAX = 2`; either a structural reason
   for the finer-scale witness or a wider search (masks above 128 bits).

8. **Commit and place the one-multiple Lean** (§2, last paragraph): 84 untracked files that already settle part of the
   residual class; then state which E1055 cases remain once both it and the dyadic families are applied.

## 5. Housekeeping found

- The order-eight dyadic sections (§22–§24) live in `docs/n8/lower/ORDER5_DISPLACEMENT_v11–v13.md`, a file series
  titled "Order five". The file names are kept (versioning); this addendum is the pointer. New order-eight dyadic work
  goes in its own series.
- No memory pointer existed for E1038–E1056; one is added with this entry
  (`project_n8_unit_residue_dyadic_lean_2026_12_12.md`, indexed in `lrc_INDEX.md`).
- Log entries E1022 and E1025–E1037 are placed neither by map v6 (fold to E1020, plus E1021, E1023, E1024) nor by this
  addendum.
- The nested-repo commits of 2026-12-12 are on no remote; the `.out` artefacts are git-ignored (`*.out`) and newer than
  the 2026-12-08 backups.
- Nested repo: the modules in the §2 table are committed; the one-multiple modules (§2, last paragraph) are untracked. Outer repo (notes, log, scripts): uncommitted.
