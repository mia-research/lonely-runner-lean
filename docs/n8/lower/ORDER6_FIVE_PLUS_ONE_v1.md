# Order six as five plus one: what the lower order gives, and what the open regions need (v1)

2026-12-14. Lower-order study case under RULES v6 rule 3; not an order-eight step. Owner, chat 2026-12-14:
*"I think we now need to import lower orders because for example 1,1.1,3 4,5, 6 can be view as a order 5 global
isolations proximity with 1,3 and an addon so a 5+1 scenarion"*; on the remaining obligation: *"lets look at what
is need here and investigate and explore this area"*. Order five is the owner's native order (ruling 2026-09-25),
so its use here is not an import of a literature method.

Reading model: subject's readings divided by its nearest, `1 ≤ b ≤ c ≤ d ≤ e`, `R = 6 t d_min`. By
`existenceAtN_iff_lr` [L] (E1075) this reading space is all of order six.

## 1. The owner's example, exact (`grid/owner_example_1_11_v1.py/.out`)

Speeds `(1, 11/10, 3, 4, 5, 6)`, each subject at its own `d_min`, exact cascade:

| subject | readings | landing |
|---|---|---|
| `1` | `1, 20, 30, 40, 50` | `R = 11/10`, 3 moves |
| `11/10` | `1, 19, 29, 39, 49` | `R = 1` |
| `3, 4, 5, 6` | all `≤ 5` | `R = 1` (first gate) |

Subject `1`, the subject whose nearest runner is the add-on: its other readings `2, 3, 4, 5` are a grid of
step `1` with residues `2, 3, 4, 5` mod 6, none `0`. At `t = m + 1/6` and `t = m + 5/6` their phases are
`1/3, 1/2, 2/3, 5/6` (and the mirror image), each at distance at least `1/6` from the integers. This is
`occupancy_iff` [L] (E1075) read for one subject: at a grid instant the subject is clear of every grid runner
that does not share its slot. The add-on reading `1/10` is clear only for `t ∈ [5/3, 25/3]` (mod `10`); the first
grid instant there is `t = 1 + 5/6 = 11/6`, which is `R = 6 t d_min = 11/10`, the cascade's landing. So the lower
structure here is an order-SIX grid with the subject's slot otherwise empty, exact (displacement `0`), and the
add-on chooses the lap `m`. Read as order five it is not a grid of distinct slots: the speeds `1, 3, 4, 5, 6` are
`1, 3, 4, 0, 1` mod 5.

## 2. What order five gives with existence only (in Lean)

Order five is already used natively at order six: `six_high_fast` (`e ≥ 5d`), `six_slow_end` (`b ≤ 25/24`),
`lift_interval` and the three chain cones (`OrderSixLiftN`, `OrderSixSlowN`, `OrderSixChainN`). The mechanism
in each: order five on four of the readings gives a lonely instant at `1/5`; at order six that instant has slack
`1/5 − 1/6 = 1/30`, so all four stay clear on a window `|R − S| ≤ 1/(5r)` (`r` the largest of the four), with
`S` somewhere in `[6/5, 24/5)`. A proof does not know where `S` is. The add-on reading `x` is clear somewhere in
every such window when its blocked zones (length `2/x` in `R`) are shorter than the window (`2/(5r)`): `x ≥ 5r`,
which is `six_high_fast`; or when `x` is clear on the whole range of `S`, which is `six_slow_end` (`x` within
`25/24` of the reading `1`). [P, from the Lean statements] For an add-on between those two, existence of an
order-five instant is not enough: the instant has to be located.

## 3. Located order-five instants: an exact test (`grid/five_plus_one_v3.py`, `five_plus_one_gap{1,2,3}_v3.out`)

A φ(5) grid locates its instants: `t = k/(5h)`, `gcd(k, 5) = 1`, recurring with period `1/h`. Test, exact
(`Fraction`): for each reading taken as the add-on, the other four must be `h q_i` up to displacement with every
`q_i` nonzero mod 5 (the subject's slot is `0`), and at an instant `t = k/(5h)` with `1 ≤ 6t ≤ 11` each
displacement times `t` must be at most `1/30` (the order-five slack `1/5 − 1/6`), so the grid forces those four
clear; the add-on is then checked exactly. Scales tried: `h = r_i/q`, `q ≤ 24`. Samples: 150 tuples per region,
seed 1 (`five_plus_one_v1.sample`, readings rounded to denominator `1000`).

| region | tuples | with a witness | of these, residues also distinct mod 5 | witness at the cascade landing | witness R / landing, max (exact ratio, rounded) |
|---|---|---|---|---|---|
| `8 < b < 100`, ratios `≤ 2` | 150 | 66 | 5 | 0 | 10.8 |
| `b ≥ 100`, `d − b > 8`, `e < 5d`, ratios `≤ 2` | 150 | 38 | 4 | 0 | 10.8 |
| `b ≤ 8`, one ratio in `(2, 5)` | 150 | 133 | 9 | 0 | 10.52 |

[T exact on these samples; restricted form] A located order-five instant, with the four readings clear because of
the grid, exists for 237 of the 450 samples, at instants up to `R = 11`; none is the cascade's landing, which in
these regions comes earlier (§4). Distinct residues (global isolation of the five) is rare: 18 of 450. So the
order-five instant that the five-plus-one picture supplies is a subject-only one, and it is a sufficient witness
of existence, not the cascade's landing. No witness means none of this restricted form (scales `r_i/q`,
`q ≤ 24`, `R ≤ 11`), not that none exists.

Superseded versions, kept as a record and not evidence: `five_plus_one_v1` (vacuous: every band exit
`(6l + 1)/(6x)` is `k/(6h)` with `h = x`, so all 450 passed) and `five_plus_one_v2` (required the four residues
pairwise distinct mod 5, which is global isolation; the subject needs only nonzero residues; 48 of 450).

## 4. Where the open regions land (`grid/open_region_landings_v1.py/.out`)

[T exact on the same samples]

| region | max `R` (exact) | max `(R − 1) b` (exact value, rounded here to 2 places) | `R = 1` | max moves |
|---|---|---|---|---|
| `8 < b < 100`, ratios `≤ 2` | `775000000/553824999` | `4.09` | 28 | 4 |
| `b ≥ 100`, `d − b > 8`, `e < 5d` | `54500/51959` | `7.28` | 33 | 8 |
| `b ≤ 8`, one ratio in `(2, 5)` | `3500/1481` | `4.81` | 42 | 7 |

In the first two regions every sampled landing is within about `1.2` laps of `b` after the gate (one lap of `b` is
`6/b` in `R`). The slow reading `1` is clear on all of `[1, 5]`, so in this picture the reading `1` is the add-on
that never blocks, and the question is four fast readings clearing together within a bounded number of laps of `b`
from their phases at `R = 1`: in `s = b(R − 1)`, each fast reading `x` moves at rate `x/b ∈ [1, 8]` from phase
`x mod 6`. That is the "four fast readings" core named open in `ORDER6_PLAN_v4` §4; the three-fast wait (`6.052`
units, [OBS] there) is its three-reading version.

Rule 10 (the early landings). (i) Feature: bounded ratios with `b` large land within about one lap of `b`.
(ii) What forces it: not understood. The rate `x/b` alone does not force it: the 35 common-piece exceptions of
`ORDER6_PLAN_v4` §4 (offsets below `3`) have no common piece of length `2/d` in any lap, and are handled by the
far/near covers of `six_high_bounded` (`b ≥ 100`) or are open.
(iii) Not decided whether this is the mechanism of `six_high_bounded`'s far cover (`b, c, d` clear on a short piece
in every lap of a window) or a different one.

## 5. What is needed (obligations, from §2 to §4)

1. A **short-wait lemma for four fast readings**: for `b ≥ B` with ratios in a bounded range and offsets outside an
   explicit neighbourhood of the AP, some `R ∈ [1, 1 + K/b]` clears `b, c, d, e`. The samples suggest `K` near
   `8` (§4); not proved. With it, the reading `1` is clear for free (`R ≤ 5`).
2. The **near-AP neighbourhood** by the far/near covers at a lower `B` (the cover search at `B = 30, 24, 20, 16` is
   running; `B = 50` [T exact, search only, not emitted to Lean]: every cell resolved for `d − b ≤ 8` in `gap/order6_gap_cover_lowB_v1.out`).
3. **Bounded boxes** by Lean trees (`b ≤ 8`, ratios `≤ 2`: [L], 13 `treeB*` theorems, `ORDER6_PLAN_v4` §2; `b ∈ [8, 16]`: trees generated, Lean build running).
4. The **5+1 grid lemma** at every order (§1, §3): the subject's other readings, except one add-on, are
   `h q_i` with displacement `δ_i` and `q_i` nonzero mod `p`; at `t = k/(p h)`, `gcd(k, p) = 1`, with
   `max δ_i · t ≤ 1/p − 1/n` and the add-on clear at `t`, the subject is lonely. For `p = n` the slack is `0`
   and only exact grids qualify (the owner's example); for `p = n − 1` the slack is `1/(n(n − 1))`. What it
   needs beyond `occupancy_iff` is a bound on the first `k` at which the add-on is clear, in terms of the
   add-on's reading over `h`; not stated yet. Owed in Lean. It does not by itself say where the cascade lands
   (§3).

Not claimed: any bound for the open regions; the 5+1 lemma is stated in part, not proved (§6 has its exact-grid case as [P]).

## 6. Grid plus one add-on: the add-on's wait (owner, 2026-12-14)

Owner, chat 2026-12-14: *"Just like 1, 1.1, 3, 4, 5, 6 takes 1.1 a lap(s) to eventually compound the separation
between 1 and 1.1 for isolation any arrangement not directly relatable to a arrangemnt will just take a little more
time for the isolation to appear"*.

**Exact grid, one add-on** (`grid/grid_addon_wait_v1.py/.out`). The subject's grid readings `h q_i`, `q_i` nonzero
mod 6, are clear at every `t = (6m ± 1)/(6h)` (`occupancy_iff` read for one subject, §1); the grid recurs every
lap `1/h`. The add-on reading `x = r h` is clear at `t = (6m + 1)/(6h)` iff `dist(r m + r/6, Z) ≥ 1/6`: its
phase steps by `ρ = dist(r, Z)` per grid lap. Statement: unless `r` is an integer divisible by 6 (the add-on in
the subject's slot), the first such `m` is at most `max(1, ⌈1/(3ρ)⌉)` (`m = 0` when `ρ = 0`).
- [P] Argument (docstring of the script): the subject's band `(−1/6, 1/6)` has length `1/3`. If `ρ ≥ 1/3`, two
  consecutive phases cannot both lie in it. If `ρ < 1/3`, the phase moves by `ρ < 2/3` in one direction, so it
  cannot step over the clear arc of length `2/3`, and leaves the band within `⌈1/(3ρ)⌉` laps.
- [T exact] Every `r = a/q`, `q ≤ 60`, `0 < r ≤ 30`: 33,055 tested, 5 excluded (`r` an integer divisible by 6),
  0 violations; the largest `m ρ` is `17/30`, at `r = 43/60`.
- In the owner's example `r = 1/10`, `ρ = 1/10`, bound `4` laps; the landing `t = 11/6` is the `6m − 1` branch at
  `m = 2`.
- Lean: owed (with `occupancy_iff` it gives a lonely instant for every exact grid plus one add-on, with a bound).

**Grid moved off, one add-on** (`grid/grid_addon_drift_v1.py/.out`). Speeds `1, 1 + σ, 3 + ε, 4 − ε, 5 + 2ε, 6`,
subject `1`, `σ ∈ {1/10, 1/20, 1/50, 1/100}`, `ε ∈ {0, 1/1000, 1/200, 1/50, 1/20, 1/10}`. [T exact on these 24]
The cascade's first lonely instant `t` against the exact-grid instant `t0` of the bound above: `t/t0` lies in
`[20/23, 67/55]`; `t = t0` in 11 cases: the 8 with `ε ≤ 1/1000`, and `(σ, ε) = (1/10, 1/200), (1/10, 1/50), (1/20, 1/200)`.
The largest, `67/55`, is at `σ = ε = 1/10` (`t = 67/30`, 8 moves).

Rule 10 for the 13 cases with `t ≠ t0` (`grid/grid_addon_drift_why_v1.py/.out`):
(i) Feature: `ε ≥ 1/200`. In all 13 the cascade instant is not a grid instant (`6t` is not an integer `≡ ±1`
mod 6); 4 are the gate `R = 1`. (ii) What forces it. One case is later (`σ = ε = 1/10`): at `t0` the moved
reading `21/10` (residue `2`) is in the band; this is the drift budget of item 2 below. Twelve are earlier: in 7
of them a moved reading blocks `t0` as well, and in the other 5 `t0` is still lonely; in each
the cascade meets a non-grid lonely instant before `t0`. Why those non-grid instants are lonely: not understood.
(iii) The later case is the drift-budget mechanism; the earlier ones are a different mechanism, not identified.

What the owner's statement needs for an arbitrary arrangement, from the above:
1. Exact grid plus one add-on: the bound above, `[P]`, Lean owed.
2. A grid moved off by `δ`: at `p = 6` a grid reading with residue `±1` sits at distance exactly `1/6` at grid
   instants, so it has no slack, and a drift of either sign pushes it into the band on one of the two branches
   `6m ± 1`. Readings with residue `±2` or `3` have slack `1/6` and `1/3`. At `p = 5` every reading has slack
   `1/30` (§3). The extra time the add-on needs (`⌈1/(3ρ)⌉` laps) has to fit inside the time the drift allows
   (`slack/δ`). Whether the 24 landings above are instants of a moved grid is not checked.
3. More than one add-on (`4 + 2` and further), and arrangements with no grid within a useful `δ`: not looked at.

The cascade still lands on every sample of every region (§4), and §3 shows grid-explained instants for about half
of the samples, none at the landing. So the statement "a little more time" holds on these samples [T exact on the
samples]; a bound on the extra time for every arrangement is the open obligation of §5, item 1.

## 7. Grid nearness by order (owner, 2026-12-14)

Owner, chat 2026-12-14: *"As n increases, it becomes harder and harder for arrangements not to be near grid global
isolations because you are adding runner between the slowest and fastest. Does that help us maybe say lower orders
have a special case but gernalising to larger n will be easier?"*

Test (`grid/grid_nearness_by_order_v1.py`, `grid_nearness_by_order_s{1,4}_v1.out`, exact). For each order
`n = 4, …, 9`, 100 samples: the subject's `n − 1` readings, nearest `1`, the rest uniform on `[1, S(n − 1)]`
(`S = 1` and `S = 4`, denominator `1000`): runners added between the slowest and the fastest. A witness is a
located grid of order `p = n − 1` (slack `1/p − 1/n`): `t = k/(p h)`, `h = r_i/q`, `q ≤ 24`, `1 ≤ n t ≤ 11`, every
reading `h q_j + δ_j` with `q_j` nonzero mod `p` and `max |δ_j| t ≤` slack; "global" if the residues are also
pairwise distinct; "+1 add-on" allows one reading off the grid, checked clear exactly.

[T exact on these samples; restricted form]

| `n` | on grid, `S = 1` | +1 add-on, `S = 1` | on grid, `S = 4` | +1 add-on, `S = 4` | max landing `R`, `S = 4` (rounded) |
|---|---|---|---|---|---|
| 4 | 90 | 100 | 95 | 100 | 1.9384 |
| 5 | 52 | 97 | 70 | 99 | 1.8584 |
| 6 | 19 | 92 | 27 | 86 | 2.0174 |
| 7 | 3 | 43 | 4 | 43 | 1.8801 |
| 8 | 0 | 6 | 2 | 10 | 1.7961 |
| 9 | 0 | 4 | 0 | 1 | 1.9592 |

- Global (distinct residues): 0 of 1,200 samples.
- Witness at the cascade landing: 0 of 1,200.
- `S = 1`: every landing is `R = 1`. With every reading at most `n − 1`, all readings are clear at the first gate; this is the first-gate slab, proved for every `n`.

On these samples the share with a located grid witness falls as `n` rises, with and without one add-on. A count
gives a reason, not checked beyond these samples: the slack `1/p − 1/n = 1/(n(n − 1))` shrinks, and more readings
must sit near one grid at once. The landing does not move up with `n` on these samples (`S = 4`: at most about
`2.02`), so the cascade lands early without a grid. In this restricted form, grid nearness does not supply the
landing at larger `n`; the first-gate slab does for `S = 1`. Other metrics of "near a grid" (other `p`, larger
`q`, several add-ons) are not tested.
