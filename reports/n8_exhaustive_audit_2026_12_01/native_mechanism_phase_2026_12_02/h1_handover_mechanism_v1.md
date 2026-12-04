# H1 actual-cascade handovers on the existing 234 domains — v1

Rules: 1, 8, 13, 15, 18, 20, 22. Fixed-population mathematical derivation on the already reconciled 234 stored 35–37 domains. No new arrangement population, cascade execution, generator, Lean invocation, source edit, SQLite/current-state write, or floating arithmetic was used. Exact rational inequalities only. This is a handover derivation from the existing domain hull and the existing native max-step law; it is not a newly typechecked Lean theorem or a full first-landing classification.

## Scope and normalization

The population and closed hull are exactly those in `../batch6_caps_reconciliation_v1.md` and `../batch6_caps_plane_record_v1.json`:

```
g0=1
g1 ∈ [99/32,201/64]       g2 ∈ [237/64,15/4]
g3 ∈ [67/16,17/4]          g4 ∈ [167/32,21/4]
g5 ∈ [7,225/32]            g6 ∈ [2339/64,1175/32]
h1 = g6−7g4.
```
The report treats `R=8U`, where `U` is the native cascade comparison instant. Thus `U=R/8`; this is the scale at which the existing side-window denominators `n/g_i` and open bad zones `(8k−1,8k+1)` are expressed. `R=1` is the normalized base entry. In the positive-speed arrangement setting all denominators are positive.

The native source law is `step(insert s ds,U)=max(step(ds,U), labelledOpening(s,U))` (`NativeOneReaderDeformation.insert_step`, lines 64–66). In a blocked zone `(8k−1,8k+1)` the added reading's scaled next opening is `(8k+1)/s`; on a closed gap endpoint it does not block. This is exactly the max/face distinction in `NativeOneReaderDeformation` lines 68–90 and the stop/lap equivalence in `RatioDecisions.inWay_at_stop_iff` lines 55–60. The source proves a supplied move/entry law; the arithmetic below supplies its conditions for this fixed hull.

## Closed-domain forced handovers

### 1. Base entry `R=1`

All `g1,…,g4` lie in the closed clear band `[1,7]`; `g6` lies in `[33,39]`, the next closed clear band; and `g0=1` is clear. For `g5`, the closed endpoint `g5=7` is clear. If `g5>7`, the hull gives `g5≤225/32<9`, so `g5` is strictly in the open bad zone `(7,9)` and alone blocks at this entry. Its opening is `R=9/g5`.

Therefore:

- `g5=7`: the cascade is fixed at `R=1`; this is a boundary case, not a moved case.
- `7<g5≤225/32`: the first move is forced to `R=9/g5`.

No inference here uses a positive slack assumption; the endpoint `g5=7` is included.

### 2. Entry `R=9/g5` when `g5>7`

At this stop, `g5 R=9`, a clear endpoint. The other lower readings satisfy `g_i R≤9(21/4)/7=27/4<7` for `i≤4`. For the top reading, the full hull gives

```
9g6/g5 ≥ 9(2339/64)/(225/32) = 21051/450 > 41,
9g6/g5 ≤ 9(1175/32)/7 = 10575/224 < 49.
```
Thus `g6` is clear in `[41,47]` when `9g6≤47g5`, is in the open bad zone `(47,49)` when `9g6>47g5`, and cannot reach its upper edge `49` anywhere in the hull. Exact branch:

- `9g6<47g5`: all readings clear; cascade fixed at `R=9/g5`.
- `9g6=47g5`: closed-boundary clear; cascade fixed at `R=9/g5`.
- `47g5<9g6<49g5`: `g6` alone blocks and forces `R=49/g6`.

This accounts for the closed tie `9g6=47g5`; it must not be folded into the moving branch.

### 3. Entry `R=49/g6`

Write `h1=g6−7g4`. At this entry `g6 R=49`, a clear endpoint. The batch-6 whole-hull comparisons place all other readings in clear bands except for the side-selected `g4` condition:

- `h1>0`: `49g4/g6<7`; all readings are clear and the cascade is fixed at `R=49/g6`.
- `h1=0`: `49g4/g6=7`; the closed endpoint is clear, so it is fixed at `R=49/g6`. The two recorded windows coincide at `49/g6=7/g4`.
- `h1<0`: `7<49g4/g6<9`; the lower strict inequality is equivalent to `h1<0`, and the upper strict inequality is domain-uniform (`49g4−9g6≤−4587/64<0`). Thus `g4` blocks and forces `R=9/g4`.

For the negative side, `g5` is clear since `49g5/g6∈[9,15]`; the remaining lower readings are clear by the existing hull inequalities. This is the first actual cascade consequence of the h1 switch. It does not assert that the chosen clear endpoint is unconditionally the first landing: the preceding `9/g5` / `49/g6` branch conditions still have to hold.

### 4. Negative branch entry `R=9/g4`

Assume the actual prefix selected `R=49/g6` and `h1<0`, so it then moved to `R=9/g4`. The strict hull bounds are

```
201/28 = 9(67/16)/(21/4) ≤ 9g3/g4 ≤ 9(17/4)/(167/32) = 1224/167 < 9,
```
so `g3` is strictly in `(7,9)` and forces `R=9/g3`. All other readings are clear throughout the same hull and branch:

- `g4 R=9` is a clear endpoint;
- `12 ≤ 9g5/g4 ≤ 2025/167 < 15`;
- `7017/112 ≤ 9g6/g4 < 63`, where the strict upper inequality is exactly `h1<0`; the lower bound exceeds `57`;
- `9g2/g4≤1080/167<7`, and `g1,g0` are smaller still.

This is an exact full-hull forcing result for the negative branch, not a trace sample.

### 5. First coupled negative-branch handover at `R=9/g3`

At this stop, `g3 R=9`. The second reading is necessarily in the open bad zone:

```
2133/272 = 9(237/64)/(17/4) ≤ 9g2/g3 ≤ 9(15/4)/(67/16) = 540/67,
7 < 2133/272 ≤ 9g2/g3 ≤ 540/67 < 9.
```
It contributes opening `9/g2`.

The `g5` reading has the exact comparison

```
252/17 = 9·7/(17/4) ≤ 9g5/g3 ≤ 9(225/32)/(67/16) = 2025/134 < 17.
```
Thus it is in the open bad zone `(15,17)` iff `9g5>15g3`; equality `9g5=15g3` is clear at the closed endpoint 15. When blocked it contributes opening `17/g5`.

All other readings are clear on the hull: `9g1/g3≤1809/268<7`; `9g4/g3∈[9,15]`; `9g6/g3∈[73,79]`; and `g0` is in `[1,7]`. The exact native max-step law therefore yields

```
R_next = 9/g2                         if 9g5≤15g3,
R_next = max(9/g2,17/g5)              if 9g5>15g3.
```
On the second branch, `9/g2 > 17/g5` iff `9g5>17g2`; the openings tie iff `9g5=17g2`; and `17/g5>9/g2` iff `9g5<17g2`. The hull does not decide these comparisons. At equality the two readings have simultaneous opening; the native max law preserves the tie. This is the first exact coupled branch; continuation must retain both inequalities rather than select a setter from a representative point.

## What this establishes and what remains open

**[P: exact derivation from the stored closed hull + source law]** The stated branches through `R=9/g3` follow for every point in the relevant closed hull/branch. The three requested boundary cases are explicit: `g5=7`, `9g6=47g5`, and `h1=0`. On the negative branch, `R=9/g4` and `R=9/g3` are forced before the coupled `(g2,g5)` choice.

**[TREE: existing source]** `NativeOneReaderDeformation.insert_step` is the actual max law; `displacing_move` and `unchanged_move_iff` give exact opening-face conditions; `NativeFixedPrefixTransport.prefix_same_iff_faces` and `first_failed_face_changes_next` give prefix/first-failure transport; `RatioDecisions.inWay_at_stop_iff`, `nextOpening_at_stop`, and `exit_le_iff` translate stops, lap memberships and exit comparisons. These are existing generic proof interfaces, not a fresh proof that this report's arithmetic has been formalized.

**[NOT LEAN-CHECKED]** This report did not run a compiler, produce a Lean theorem, or check axioms. No claim of a new checked status is made.

**[NOT UNDERSTOOD / next target]** The post-`R=9/g3` continuation is not classified here. It depends at least on the exact region split `9g5>15g3` versus `≤`, and, when both `g2,g5` block, on `9g5` versus `17g2`; later setter exits must be recalculated on each resulting stop using the same exact max/ratio law. No stored per-domain complete setter words were established by batch 6, and no unconditional first-landing equality to `49/g6` or `17/g4` follows. Continue only by deriving the next exact regions on the same 234-domain constraints (or replaying identified stored cases); do not substitute the rectangular hull at a later step if it loses correlations needed to resolve a branch.

## Source anchors

- `NativeOneReaderDeformation.lean:64–90,92–109`: inserted-reading step is the maximum; exact unchanged/displacing opening-face equivalences.
- `NativeFixedPrefixTransport.lean:26–48, 218 onward`: fixed-prefix equivalence and first failed face changes the next state. No prefix hypotheses are silently assumed beyond the entry analyzed.
- `RatioDecisions.lean:46–60, 84–92, 115 onward`: lap windows, stop equivalence and ratio comparison for exits.
- `batch6_caps_reconciliation_v1.md:22–35, 73–90`: 234 domain identity join, hull and existing side windows/rival block; `batch6_caps_plane_record_v1.json`: exact hull bounds and plane-side records.
