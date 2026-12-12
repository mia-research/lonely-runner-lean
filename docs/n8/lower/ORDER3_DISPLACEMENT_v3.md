# Order three: the displacement of the AP's isolation, located by the cascade (v3)

2026-12-12. v3 supersedes v2 and v1 (both retained). v2 added the cascade-to-place link (§4). v3
adds the arrangement-level reduction in Lean (§1, §7). Nothing at order three is owed.

First rung of the owner's lower-orders programme (chat, 2026-12-12): start at order 3
and move up only once the order is resolved in the displacement frame. Frame, from the owner's text
of the same day: the AP's global isolation is known (the φ(n) law); any arrangement is the AP with
the speeds displaced; the cascade shows where each runner's isolation goes; the proof explains what
forces the handovers and where the isolation lands, for every admissible variation.

Artefacts:
- Lean: `LonelyRunner/LonelyRunner/LRC/Spec/OrderThreePlaceN.lean`, namespace
  `LRC.SpecN.OrderThreePlace`. Axioms of `ap_global_three`, `rho_dichotomy`, `place_A`, `place_B`,
  `cascade_place_A`, `cascade_place_B`, `subject_iff_pair`, `arrangement_place_A` and
  `arrangement_place_B`: exactly `[propext, Classical.choice, Quot.sound]`
  (`experiments/n8/lower/order3_place_axioms_v3.out`). Commits `9db35483` and `26058889` in the
  nested `LonelyRunner` repo.
  No `sorry`, `admit` or `native_decide`.
- Exact check: `experiments/n8/lower/order3_place_check_v1.py` → `order3_place_check_v1.out`.

Relation to what was already proved. `SpecN.lonelyRunnerAtN_three` (§17A of `MANUSCRIPT_v21.md`)
proves order three through `FewDifferences.two_diffs_stop_within_one_move`, which says the cascade
stops after at most one move. `nearest_clear_after_move_n` in the same file already shows that the
slow reading is clear after that move. This note restates the order as places. It adds three things:
the outcome classification, the statement that each landing is the subject's **first** lonely
instant, and the AP's global instants. It also proves that the cascade lands exactly at the place.
All four are in Lean.

---

## 1. Objects at order three

Speeds `a < b < c` are positive. Gaps are `g₁ = b − a` and `g₂ = c − b`. Write `λ = g₂/g₁` for the
one shape parameter, and take scale `g₁ = 1` when giving instants. A subject has two readings (speed
differences). Loneliness depends only on their sizes: `m ≤ M`, with `m = d_min` and `ρ = M/m ≥ 1`. In Lean,
`subject_iff_pair` states this for any `v : Fin 3 → ℝ` and distinct `i, j, k`: subject `k` is lonely
at `t` (the predicate of `LonelyRunnerAtN 3`) iff `LonelyPair (min a b) (max a b) t`, where
`a = |v i − v k|` and `b = |v j − v k|`. `[L]`

| subject | readings `m, M` | `ρ` |
|---|---|---|
| `a` (slowest) | `g₁`, `g₁+g₂` | `1 + λ` |
| `b` (middle) | `min(g₁,g₂)`, `max(g₁,g₂)` | `max(λ, 1/λ)` |
| `c` (fastest) | `g₂`, `g₁+g₂` | `1 + 1/λ` |

Cascade coordinate: `R = 3·m·t`. A reading `r = d/m` is in the way at `R` when `R·r` lies within
`1` of a multiple of `3`. The cascade starts at `R = 1`, moves to the largest exit among the
readings in the way, and lands at the first `R` where no reading is in the way (map v6, D3, at
`n = 3`).

## 2. D1 at order three: the AP's global isolation `[L]`

`ap_global_three`: for speeds `s, s+1, s+2`, every runner is at distance at least `1/3` from both
others at `t = 1/3` and at `t = 2/3`. These are the two units of `ℤ/3` (`φ(3) = 2`). Each reading is
`±1` or `±2`, and every product with a unit is a nonzero residue mod 3.

At these instants the three runners sit at `s/3`, `s/3 + 1/3` and `s/3 + 2/3`. Every pairwise
distance is **exactly** `1/3`. The AP's isolation is tight for every runner on both sides. So any
deviation that brings a reading across a boundary pushes it into the way.

## 3. D2 at order three: the deviation is one number per subject

Modulo scale, the arrangement is `λ`, and each subject sees only its own `ρ`. The AP is `λ = 1`: the
end subjects have `ρ = 2` and the middle subject has `ρ = 1`. A general arrangement is the AP with
`ρ` displaced from its AP value. The slow reading `m` fixes the continuous scale, and the time scales
as `1/m`. The fast reading's ratio `ρ` is the only thing the cascade reads.

## 4. The two outcomes and the place `[L]`

`rho_dichotomy`: every `ρ` satisfies exactly one of the following.

- **A.** `ρ mod 3 ∈ [1, 2]`. At `R = 1` the fast reading is clear.
- **B.** `|ρ − 3k| < 1` for some integer `k`. At `R = 1` the fast reading is in the way.

The two cases are disjoint (`[P]`: the intervals `[3j+1, 3j+2]` and `(3k−1, 3k+1)` share no point; the Lean statement proves only that one of them holds).

**`place_A`.** In outcome A the subject is lonely at `t = 1/(3m)`, the class-1 instant of the view
through the slow reading. It is lonely at no earlier `t > 0`. There is no move.

**`place_B`.** In outcome B, `k ≥ 1`, and:
1. The subject is lonely at `t* = (3k+1)/(3M)`. There the fast reading reads exactly `k + 1/3`,
   which is its opening.
2. It is lonely at no earlier `t > 0`. Before `1/(3m)` the slow reading is in the way. On
   `[1/(3m), t*)` the fast reading lies in `(k − 1/3, k + 1/3)`.
3. The slow reading's coordinate in the view through the fast reading (unit `M/(3k+1)`) is
   `m(3k+1)/M = (3k+1)/ρ`. It lies **strictly** in `(1, 2)`.

The places are the subject's first lonely instants `[L]`.

**The cascade lands at the place `[L]`.** These statements use the repository's cascade
`MomentIterationN.move 3 {m, M}` (threshold `1/3`), started at the bound `1/(3m)`.
- `cascade_place_A`: in outcome A the bound is fixed, so the cascade makes no move.
- `cascade_place_B`: in outcome B the first move lands exactly at `(3k+1)/(3M)`, and that instant is
  fixed.

The proof squeezes the move from both sides. It is at least the fast reading's opening
(`nextOpening_le_move`, since the fast reading is in the way at the bound and its opening is the
place). It is at most the place (`move_le_of_lonely`: no move overshoots a lonely instant at or after
its start; the place is lonely, and it is not before the bound because the slow reading is in the
way there). So the cascade's landing is the place, and by `place_A`/`place_B` it is the subject's
first lonely instant. Scope: the readings as the Finset `{m, M}` of positive differences
(`m = M` collapses to one reading), with `0 < m ≤ M`.

Exact check:
12,540 subject cases (4,180 arrangements: 4,000 random rational ones, plus boundary and
near-boundary values of `λ` at 0, ±10⁻⁶ and ±1/997 around 1, 2, 3, 4, 5, 6, 7, 1/2, 1/3, 1/4, 2/3
and 3/2). The rule, the brute-force first lonely instant and the D3 cascade agree in every case.
Move count is 0 in A and 1 in B. There are 0 disagreements (`order3_place_check_v1.out`; 7,167 in A
and 5,373 in B). `[T exact]` The check is a witness. The proof is the Lean statements.

## 5. The mechanism: what changes, what forces the handover, where the isolation goes

**What changes.** `ρ` moves off its AP value. At the AP every reading sits on a boundary (§2). A
deviation keeps a reading clear or pushes it into the way, depending on direction.

**What enters the way.** Only the fast reading can. The slow reading reads exactly `1` at `R = 1`,
which is its boundary, by construction of the start. The fast reading is in the way exactly when `ρ`
lies within `1` of a multiple of `3`. In grid words: the nearest grid value `N = round(ρ)` is a
residue-0 value, or it has residue 1 with negative deviation, or residue 2 with positive deviation.
The deviation points toward a multiple of `3`. This is D1's `clear_at_bound_iff` pattern at `n = 3`.

**What the handover is.** The cascade moves to the fast reading's exit `R₁ = (3k+1)/ρ`. In time this
is `t* = (3k+1)/(3M)`. It is a change of view. Before the move the arrangement is read on the grid
through the slow reading, with unit `m`. After the move it is read on the grid through the fast
reading, with unit `M/(3k+1)`. In the new view the fast reading is on the grid at residue 1 with
deviation 0. **The lap index `k` is absorbed into the new unit.** This is the sense in which "the
grid takes care of scale": every outcome-B arrangement, whatever its `k`, becomes an outcome-A view
after one move.

**Why the opening is clear (no second handover).** The only other reading is the slow one. Its new
view coordinate is `(3k+1)/ρ`. Since `ρ > 3k − 1`, this is less than `(3k+1)/(3k−1) ≤ 2`, with
equality only at `k = 1` in the limit. Since `ρ < 3k + 1`, it is more than `1`. So in the new view
the slow reading has residue 1 with positive deviation or residue 2 with negative deviation, and it
is clear. Measured in `R`, the fast reading's blocked zone has width `2/ρ`. Being in the way at all
requires `ρ > 2`, and then `2/ρ < 1`, which is the length of the slow reading's clear window
`[1, 2]`. At order three these two thresholds coincide: `ρ > 2` is exactly what being in the way
needs and exactly what puts the exit inside the slow window.

**Where the isolation goes, near the AP.** Take `λ = 1 + e`, with `g₂ > g₁` when `e > 0`.
- Subject `a`: `ρ = 2 + e`. Outcome B with `k = 1`. The isolation moves from `t = 1/3` to
  `t* = 4/(3(2+e))`, which tends to `2/3` as `e → 0+`. That is the AP's **other** global instant
  (`u = 2`). The `u = 1` isolation is lost because the fast reading crosses `2`. The `u = 2`
  isolation survives, and its lonely component's left end is the fast reading's exit.
- Subject `b`: `ρ = 1 + e`. Outcome A: it stays at `t = 1/3`.
- Subject `c`: `ρ = 1 + 1/(1+e) ∈ (1, 2)`. Outcome A: lonely at its own class-1 instant
  `1/(3(1+e))`, which moves continuously with `g₂`.

For `e < 0` the roles of `a` and `c` swap. The exact instants are in `order3_place_check_v1.out`, for
example `e = 1/100` gives `a: 400/603`, `b: 1/3` and `c: 100/303`. The global simultaneity of the AP
splits into three individual instants at first order. One runner's isolation moves to the AP's
second unit instant. The other two follow their own slow readings.

**Global structure in `λ` (derived from the table in §1 and §4).**
- Subject `a` is in outcome B iff `λ ∈ (3k−2, 3k)` for some `k ≥ 1`.
- Subject `c` is in outcome B iff `1/λ ∈ (3k−2, 3k)`.
- Subject `b` is in outcome B iff `λ` or `1/λ` lies in `(3k−1, 3k+1)`.

Consequence: when `λ > 1`, subject `c` has `ρ ∈ (1, 2)` and is never displaced. When `λ < 1`, the
same holds for `a`. So at most two subjects are displaced, and the end subject beside the larger gap
always keeps its class-1 instant. `[P]` Each item is a one-line consequence of §1 and `rho_dichotomy`.
They are not separately in Lean.

## 6. Exceptions and boundary cases (rule 10)

| case | (i) feature | (ii) what forces the outcome | (iii) same mechanism? |
|---|---|---|---|
| AP, `ρ = 2` or `ρ = 1` | every reading on a boundary | `ρ mod 3 ∈ [1,2]` (inclusive), so A | yes; the tight limit of B as `ρ → 2+` (`R₁ → 2`) |
| `ρ = 3k ± 1` | fast reading exactly on a boundary at `R = 1` | the in-way condition is strict, so A | yes |
| `ρ = 3k` (grid value with residue 0) | the grid itself is not lonely at its class-1 instant | B, with the new view at unit `M/(3k+1)` | yes; the residue-0 grid is displaced, not a separate case |
| middle subject, `λ = 1` | two equal readings (`±1`) | A at `R = 1` | yes |

Every case is covered by `rho_dichotomy`, `place_A` and `place_B`. None is unresolved.

## 7. Status, and what carries to order four

**Order three, displacement frame: resolved.** For every arrangement of three positive distinct
speeds and every subject, the place of the isolation is named: `1/(3m)` (A) or `(3k+1)/(3M)` (B).
It is the subject's first lonely instant, and the cascade lands there after at most one handover.
Grades by domain:
- For readings `0 < m ≤ M`, both statements are `[L]` (§4). The Lean declarations quantify over
  `m, M` and the Finset `{m, M}`, not over arrangements.
- At arrangement level, `arrangement_place_A` and `arrangement_place_B` are `[L]`. For every
  injective `v : Fin 3 → ℝ` and every subject, the subject is lonely at the place and at no earlier
  `t > 0`. The cascade statements remain at reading level (`{m, M}`). That is the cascade's own
  input, the set of reading sizes. The handover's forcing inequality, `(3k+1)/(3k−1) ≤ 2`, is the
step inside `place_B` that puts the slow reading's view coordinate in `(1, 2)`. The arrangement-level
table in §5 is `[P]`.

**What order three does not test.** At order three the opening is cleared by the only other reading,
so "the other readings determine whether that opening is clear or force another handover" is
satisfied with no choice. At order four the subject has three readings. A move to the fast reading's
opening can then be blocked by the middle reading, so a second handover is possible. The repo already
has `three_diffs_stop_within_three_moves`, which is again a stopping count. The open item for order
four is to name the place in each outcome, with the forcing inequality for each handover, the same
way as here.
