# H1 actual-cascade handovers on the existing 234 domains — v2

Rules: 1, 8, 13, 15, 18, 20, 22. This version extends and supersedes only the “remaining” conclusion in v1; v1 remains unchanged. Scope is the same234 stored35–37 domains and their existing full closed domains, with the already certified common hull in `../batch6_caps_plane_record_v1.json`. No new arrangement population, cascade run, generator, Lean invocation, source edit, SQLite/current-state write, or floating arithmetic was used. This is exact rational domain arithmetic applied to the existing native step law, not a newly typechecked theorem.

## Fixed scale and native law

Use the audit’s normalized `R=8U`, so the standard open blocked bands are `(8k−1,8k+1)` in `g_i R`; their intervening closed gaps `[8k+1,8k+7]` are clear. The existing full hull is

```
g0=1; g1∈[99/32,201/64]; g2∈[237/64,15/4];
g3∈[67/16,17/4]; g4∈[167/32,21/4];
g5∈[7,225/32]; g6∈[2339/64,1175/32],
h1=g6−7g4.
```

The generic native law is `step(insert s ds,U)=max(step(ds,U),labelledOpening(s,U))` (`NativeOneReaderDeformation.lean:64–66`); `unchanged_move_iff` / `displacing_move` give the exact opening face (`:68–90`). Stop/lap conversion is the existing `RatioDecisions.inWay_at_stop_iff` (`:55–60`). Thus a reader strictly inside `(8k−1,8k+1)` adds opening `(8k+1)/g_i`; equality at either edge is clear. Existing `NativeFixedPrefixTransport.prefix_same_iff_faces` and `first_failed_face_changes_next` express the prefix/first-failure connection. No generic law is rebuilt here.

## Exact full-cascade branch tree on the hull

The first branches are the v1 derivation, retained here for a single closed result:

1. At `R=1`, all readings except `g5` lie in closed clear bands. `g5=7` is clear, so the cascade fixes at `1`; if `7<g5≤225/32<9`, only `g5` blocks and forces `R=9/g5`.
2. At `R=9/g5`, `g5=9` and all lower readings clear. The hull gives `41<9g6/g5<49`; hence `g6` blocks exactly when `9g6>47g5`. The upper inequality is automatic and strict. For `9g6≤47g5`, including equality, all readings are clear and the cascade fixes at `9/g5`. If `47g5<9g6<49g5`, `g6` forces `R=49/g6`.
3. At `R=49/g6`, all readings are clear for `h1≥0`, including `h1=0` where `49g4/g6=7`; the cascade fixes at `49/g6`. For `h1<0`, `7<49g4/g6<9` (the upper bound is `49g4−9g6≤−4587/64<0`), so `g4` forces `R=9/g4`.
4. On that negative branch, at `R=9/g4`, only `g3` blocks: `201/28≤9g3/g4≤1224/167<9`; it forces `R=9/g3`.
5. At `R=9/g3`, `g2` is always in `(7,9)` and contributes `9/g2`. `g5` is in `(15,17)` exactly when `9g5>15g3`; equality is clear. Consequently

```
E = 9/g2                                  if 9g5≤15g3,
E = max(9/g2,17/g5)                       if 9g5>15g3.
```

When both open, the comparison is exact: `9/g2 > 17/g5` iff `9g5>17g2`; equality gives simultaneous openings; below gives `17/g5` as the larger. The hull leaves these cases open, so all are retained. Every other reading is clear at `9/g3`.

### The E handover: `g1` wins each exact tie/competition

The E branches satisfy `12/5≤E≤192/79`; indeed `9/g2≤192/79`, `17/g5≤17/7<192/79`, and each is at least `12/5`. At `E`, the exact whole-hull ratio bounds place `g1E` in `(7,9)`, so `g1` blocks and contributes `9/g1`. The other readers either clear or have only these possible openings:

- `g5`: it can block at E only in the `(15,17)` band, giving `17/g5`;
- `g6`: it can block at E only in `(87,89)`, giving `89/g6`;
- `g2,g3,g4` are in closed clear bands. If `E=17/g5`, then the selected-maximum condition `E≥9/g2` also gives `9≤g2E<15`; if `E=9/g2`, then `g2E=9`.

The strict whole-hull comparisons are

```
9g5−17g1 ≥ 615/64 > 0,     9g6−89g1 ≥ 1581/32 > 0.
```
Thus `9/g1` strictly dominates both possible competing exits (`17/g5` and `89/g6`). This covers their equality/tie faces too: those readers can tie each other, but neither can tie or overtake `g1`. The next actual stop is always

```
F=9/g1.
```

### The F handover and its closed threshold

At `F`, `g1F=9`; the other hull bounds put `g4F` in `(9,17)` and `g6F` in `(103,111)`. All remaining readings are clear (`g0F∈[1,7]`, `g2F,g3F∈[9,15]`, `g5F∈[17,23]`). Therefore:

- `g4` blocks exactly when `g4F>15`, equivalently `3g4>5g1`; the tie `3g4=5g1` is clear. When blocked its exit is `17/g4`.
- `g6` blocks exactly when `g6F<105`, equivalently `9g6<105g1`; its equality is a clear endpoint, and its exit is `105/g6`.

If `g4` blocks, its exit strictly dominates any simultaneous `g6` exit because

```
17/g4 > 105/g6   iff   17g6−105g4>0,
17g6−105g4 ≥ 4483/64 >0
```

on the full hull. Thus `g4` forces `R=17/g4` whether or not `g6` also blocks.

If `g4` does not block, then `3g4≤5g1`; with `h1<0`, `g6<7g4≤35g1/3`, hence `9g6<105g1`. The hull has `9g6/g1>103`, so `g6` is strictly in `(103,105)` and forces `G=105/g6`. The threshold equality `9g6=105g1` cannot occur on this subbranch. This proves the exhaustive conditional at F, including both closed-face rules.

### The G handover and actual terminal landing

This stop G occurs only after `g4` was clear at F and `g6` blocked there. We have `G>F`, so `g1G>9`; also the full hull gives `g1G<15`. Under `h1<0`,

```
15 < 105g4/g6 < 17.
```
The lower inequality follows from `g6<7g4`; the upper follows from the hull ratio `g6/g4≥2339/336>105/17`. Thus at G, `g4` is strictly in the `(15,17)` bad band and contributes `17/g4`. All other readings are clear: `g6G=105`; `g0G∈[1,7]`; `g1G∈(9,15)`; `g2G,g3G∈[9,15]`; and `g5G∈[17,23]`. Hence the next stop is exactly `17/g4`.

At `T=17/g4`, every reading is clear. For the top reading, `17g6/g4>113` by the common hull and `17g6/g4<119` by `h1<0`; for `g5`, `17g5/g4∈[68/3,3825/167]⊂[17,23]`; the lower readings lie in their closed clear bands. Therefore the native cascade fixes at T. This is the actual landing, not just an upper bound inferred from the side window.

## Combined landing law, including boundary cases

For each point of the existing common hull / 234-domain union, the first actual fixed stop is determined by the following exhaustive tree (conditions that are not met are skipped):

```
if g5 = 7:                         R*=1
else if 9g6 ≤ 47g5:                 R*=9/g5
else if h1 ≥ 0:                     R*=49/g6
else if 9g5 ≤ 15g3:                 E=9/g2
else:                               E=max(9/g2,17/g5)
then in either E branch:            F=9/g1
if 3g4 > 5g1:                       R*=17/g4
else:                               G=105/g6; R*=17/g4
```

For `E=max(…)`, retain the subbranch comparison `9g5` versus `17g2`; equality means simultaneous E exits. Although this comparison chooses the E setter, E’s next handover is always `F=9/g1` by strict dominance. The other named equality cases are resolved as closed clear faces: `g5=7`, `9g6=47g5`, `h1=0`, `9g5=15g3`, and `3g4=5g1`. The equality `9g6=105g1` is clear but is impossible on the F subbranch where it could otherwise be a concern (g4 clear and h1<0 force strict `<`). No endpoint is promoted to a strict block.

This is a closed-domain conditional law; it does not assert that each branch is populated by one of the 234 leaves. The underlying union of all 234 closed domains lies in the checked hull and each retains the h1 side premise on the branch where it is used. The intermediate E setter varies with exact ratios, but no exception changes the subsequent F/G mechanism.

## Evidence and status

**[P: exact derived arithmetic]** The branch conditions, strict comparisons and terminal clear bands above follow from rational bounds on the fixed batch-6 hull plus the exact h1 sign. The ratio comparisons at E/F are strict, so ties with the dominating setter are impossible; candidate-reader boundary ties remain explicitly clear. A separate exact affine-bound ledger `h1_continuation_bounds_v1.json` lists35 interval checks and3 strict opening comparisons. The corresponding Python checker is a deterministic exact-Fraction affine audit on the already recorded hull; it neither samples nor generates arrangements. I independently checked the conditional implications in this report (especially the g4-clear → g6-block implication at F, and g4-blocking handover at G).

**[TREE: existing proof sources, not a new checked theorem]** `NativeOneReaderDeformation.insert_step`, `unchanged_move_iff`, and `displacing_move` provide the true max/face law (`:64–90`); `RatioDecisions.inWay_at_stop_iff`, `nextOpening_at_stop`, and `exit_le_iff` provide the stop, lap and exit-ratio equivalences; `NativeFixedPrefixTransport.prefix_same_iff_faces` and `first_failed_face_changes_next` provide exact supplied-prefix transport. Their dependencies/applicability are source-level evidence only here.

**[NOT LEAN-CHECKED]** No Lean compiler was run, no theorem was emitted, and no axiom output was checked. The arithmetic is report evidence, not formal acceptance.

**[LIMIT]** This is the h1 handover law for the existing batch-6 234-domain population under its certified hull and plane split. It is not a new universal n=8 domain reduction or universal closure theorem. It does not prove that the 234-domain population is exhaustive for all arrangements.

## Source anchors

- `../batch6_caps_reconciliation_v1.md:22–35, 73–96` and `../batch6_caps_plane_record_v1.json`: stored population, exact common hull, two window types, h1 side split and strict rival obstruction.
- `h1_handover_mechanism_v1.md`: exact derivation through the first coupled E handover; retained as the prior version.
- `h1_continuation_bounds_v1.py/.json`: exact affine ratio interval certificate/checker artifact; no Lean status.
- `LonelyRunnerFresh/Fresh/NativeOneReaderDeformation.lean:64–90, 92–109`.
- `LonelyRunnerFresh/Fresh/NativeFixedPrefixTransport.lean:26–48, 218 onward`.
- `LonelyRunnerFresh/Fresh/RatioDecisions.lean:46–60, 84–92, 115 onward`.
