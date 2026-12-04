# Parent 2 checkpoint: new A-fast-32 handover candidate

Rules: 1, 7, 8, 13, 16, 18, 20, 22.

## Fixed domain and exact residual input

The next candidate after the paid full parents 0, 48 and Root1 is saved parent ordinal 2, tuple `(2,2,4,6,7,25)`. Its closed normalized parent box is

`g0=1`, `2≤g1,g2≤3`, `4≤g3≤5`, `6≤g4≤7`, `7≤g5≤8`, `25≤g6≤26`, with sorted order.

The fixed v4 subtraction record marks it as an omitted admissible region with four positive saved-leaf intersections and seven strict-sorted open residual cells. Each residual record is `[2,lo1,…,lo6,hi1,…,hi6]` in sixteenth offsets from `(2,2,4,6,7,25)`; the sorted interior is also required. The seven exact rows are preserved in `band2529_population_sorted_residual_cells_v4.jsonl.gz`. The root1 closed-domain theorem does not cover these cell interiors: here `g4>6`; only the shared face `g4=6` is within Root1Domain. No whole-cell containment in a new branch is claimed below.

## Actual subbranch: start → E → A → F4

Write physical times as `T/8`, with scaled `E=9/g5`, `A=9/g4`, and `F4=33/g6`. On the following exact guard inside the parent-2 box:

- `7<g5`;
- `7*g5<9*g4`;
- `9*g6≤31*g5`;
- `9*g3≤7*g4`;
- `31*g4<9*g6<33*g4`;

the actual native reader comparisons give `1/8→E/8→A/8→F4/8`.

At the start, every reader except g5 is clear: g_i/8 lies on a closed clear face or within the first clear strip for g0,g1,g2,g3,g4,g6. Since `7<g5≤8`, g5 is strictly active. At E, the scaled ratios `9*g_i/g5` for i=0,1,2,3 lie in `[1,7]`; g5 is exactly at its integer opening; g6 lies in `[225/8,31]`, below its first active strip `(31,33)`. The guard gives `7<9*g4/g5<9` (using g4<g5 in this start branch), so g4 is the unique active reader and its next opening is A.

At A, g0,g1,g2 lie in `[1,7]`; g3 is clear on the closed face `9*g3≤7*g4`; g4 is at its integer opening; and `9<9*g5/g4≤12`, so g5 is clear. The only active reader is g6, with scaled ratio strictly in `(31,33)`. Its next opening is F4. There is no setter tie on this branch; the g3-clear equality is included, while both fast-phase boundaries are strict because they are open active faces.

At F4, all seven readers are clear. For g0,g1,g2,g3 the scaled products `33*g_i/g6` lie in `[1,7]`. For g4, `9*g6<33*g4` gives `33*g4/g6>9`, while `33*g4/g6≤231/25<15`. For g5, `9*g6≤31*g5` gives `33*g5/g6≥297/31>9`, while `33*g5/g6≤264/25<15`. The g6 product is exactly 33. These are closed clearance inequalities; equality at a clear endpoint is retained.

This is the same native maximum-opening mechanism (unique active setter followed by its next opening), with a different fast phase than the paid Root1 A→G ratio-39-to-41 endpoint. It is a precise conditional continuous subdomain of parent 2, not yet compiler-checked or connected to a whole saved residual cell. The existing Root1 move/selector modules are typed on Root1Domain, so they cannot be cited as a paid Root2 prefix adapter; these comparisons must be formalized for this exact box. The result does not yet discharge other parent-2 histories.

## Exact branch reduction and remainder

For parent 2, `ReachesX ∧ X5Band` is impossible. Its G-route contradicts `39*g4≥234≥9*g6`. The E/direct route with X5 would multiply the three strict inequalities to require `735<729`. The F/direct route gives `155*g3<27*g6`, and then `g4<(243/1085)*g6≤6318/1085<6`, contrary to `g4≥6`.

Also `ReachesX ∧ WBand` is impossible: the G-route yields `385*g3<369*g3`; the direct route plus W's `55*g3<9*g6` gives `g3<234/55<14/3`, while `7*g4<9*g3` and `g4≥6` require `g3>14/3`. Thus any actual X-reaching trajectory here has neither the previously paid X5 nor W anchor. The complement may reach XClear or the Z phase, and a non-X-reaching trajectory may stop earlier. Those histories and their consumer joins remain **NOT UNDERSTOOD** at this checkpoint. The A-fast-32 branch above is a new conditional actual prefix only; do not promote it to all of parent 2 or infer a same/different root type.

## Paid reuse and provenance

Reuse candidates: `Fresh.Cascade.ratio_clear` for exact clearance windows; the native maximum-opening/nextOpening laws; and the already-paid positive-start/later-lonely `exists_fixed_of_lonely` converter, tagged `[PROVISIONAL: counting tool]` if used after the F4 clearance proof. Root owns any Lean compilation and final credit. No new vectors, populations, sweeps, or cascade/certifier runs were used.

Input/source hashes read:

- original parent tuple array `experiments/n8/bandwin_2529_resisters_v1.json`: `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040`
- exact sorted residual cells v4: `6a50f9fa1251629cfd8d60fb9e5fa543a15925ff56bdd470aa7e7de2a356def5`
- parent status v4: `b8859f68d5e9c839b3469935e893ba9b6f8135ec81b326b0b69daee95d47ce88`
- paid Root1 anchor module (read for scope boundary): `dc900931aabec23f82ee310b4a4f223132856c5e5514cf4386052cbbbb771181`
- Root1 transfer module (read for source interface): `f6e1fbddccfbfdb9a6fcd2f55c10d1cd77fd1db773478337c4cd7a9bb94c091f`
- Root1 actual-prefix module (read for source interface): `d04712397177f30014471435a02560d3fe54e0880011e292ce59737f23effaad`
