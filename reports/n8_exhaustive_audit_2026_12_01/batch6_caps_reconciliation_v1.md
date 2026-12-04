# Batch 6: all234 stored35–37 caps leaves reconciled

Rules: 13, 15, 17, 18, 20, 22. Fixed stored-domain audit on2026-12-01. No arrangement generation/sweep, certificate producer or cascade-checker execution, Lean invocation, active source edits or proof repairs. Exact Fraction arithmetic only. Existing covering steps are **[PROVISIONAL: covering]**, supporting retained-window clearance and its existing cascade landing bridge.

## Outcome and precise extent

[P/T234/234; TREE] All234 current `caps` roots are identified, by exact (D,n) identity, among the290 older plane-certificate roots. Every one strictly straddles the same already recorded plane

`h1 = ρ7 − 7ρ5 = g6 − 7g4`.

The **two existing plane-side window types**, recorded in `frontier_plane_census_v1.pkl/.out` and E847, suffice for the entire closed real domain of every one of these234 leaves. The audit verifies their exact linear conditions for all points in each leaf, not representative centres, corners-as-arrangements or sampled traces. In fact all conditions except the side-dependent window-order condition hold on one containing rectangular hull of all234 leaves.

This changes Batch5's “geometric forcing not understood” status for these particular234 stored leaves: their retained-window/clear-point forcing is now reconciled to the existing h1 mechanism. It does **not** classify each actual cascade's complete setter word or assert that the chosen clear point equals its first landing. No representative point traces were generated. No new Lean records or current h2941 integration theorem were created, and this is not a universal band covering result.

The complete234-row ledger and every exact field bound are in `batch6_caps_reconciliation_v1.json`; `batch6_caps_reconciliation_v1.py` reproduces the identity joins and source-domain arithmetic without running existing search/checker/generator code. `batch6_caps_plane_record_v1.json` records the existing two types, hull conditions and rival-endpoint derivations; it is an audit artifact, not emitted proof data. All23 hashed source/data/log artifacts match the census and remain unchanged across the audit read.

## The existing record, recovered without recertification

[TREE] The current manifest has234 failed records, all `why=caps`, from the377-root D64 input. Each current stored leaf index matches its exact original377-root (D,n), and all234 appear in `frontier_box_dfs_v1_leaves64_35_37_wleaves_64.txt`'s290-root set. No population was inferred from similar counts.

`frontier_plane_census_v1.pkl` contains a Counter with exactly these two keys, each counted290 times:

- Path`((0,'+'),)`; type`((49,5),(7,3),(1,1,1,1,9,49))`.
- Path`((0,'-'),)`; type`((17,3),(119,5),(9,9,9,17,17,113))`.

The descriptor index is zero-based amongρ2…ρ7. The final tuple contains **exit numerators8j+1**, not the lap indices themselves. `frontier_window_cert_v1.py:wtype` builds precisely those numerator descriptors; `frontier_plane_census_v1.py:cert_poly_rec` records them. Translating to the current Fin7 API gives:

| Existing side | Window[X,Y] | Current j vector including pinned g0=1 |
|---|---|---|
|h1≥0| `[49/g6, 7/g4]` | `[0,0,0,0,0,1,6]` |
|h1≤0| `[17/g4, 119/g6]` | `[0,1,1,1,2,2,14]` |

The pickle was decoded using a restricted data-only loader permitting only `collections.Counter`; no producer script was imported or executed. The decoded keys were asserted equal to the two records above. The stored output also states290/290 certified, exactly two terminal side regions per leaf, and a single h1 split. E847 (log:18655–18667), especially its item3, already describes the same two types and all290 domains. This is recovered existing work, not a newly discovered type family.

## Whole-leaf conditions in the current typed API

[TREE] `SideWindowCert.lean:1160` defines SideWindowCertV. Besides faces/pin/positivity it requires, on side vertices, the five families

```
hv1: g_ka ≤ na*g0
hv2: na*g_kb ≤ nb*g_ka
hv3: nb*g0 ≤ 7*g_kb
hv4: (8*j_i+1)*g_ka ≤ na*g_i       for every i
hv5: nb*g_i ≤ (8*j_i+7)*g_kb       for every i
```

The audit uses exactly these conditions with combined coefficients when the same index occurs on both sides; it does not treat the two occurrences as independent endpoint choices. For a linear formΣc_i g_i on a rectangle, its exact upper bound isΣc_i hi_i for positive coefficients plusΣc_i lo_i for negative coefficients. A nonpositive maximum proves that inequality for **every real point** in the rectangle.

The containing hull is:

| Reading | Lower | Upper |
|---|---:|---:|
|g0=ρ1|1|1|
|g1=ρ2|99/32|201/64|
|g2=ρ3|237/64|15/4|
|g3=ρ4|67/16|17/4|
|g4=ρ5|167/32|21/4|
|g5=ρ6|7|225/32|
|g6=ρ7|2339/64|1175/32|

[P] Both existing records satisfy hp0, hlo, nonnegative lower faces and strictly positive denominator lower faces on this hull. Every hv1/hv3/hv4/hv5 maximum is nonpositive already on the **whole hull**, hence on each stored leaf and on its side vertices. hv2 is the one side-dependent condition:

- Positive side: `49*g4−7*g6 = −7*h1 ≤0` when h1≥0.
- Negative side: `17*g6−119*g4 = 17*h1 ≤0` when h1≤0.

These identities provide hv2 throughout the side, not just at its corners. The current typed side uses `a·g≤0`: choose a=7e4−e6 for the positive branch and a=e6−7e4 for the negative branch. `sideVertex_side:1201` supplies that sign, and `sideVertex_box:1208` supplies containment. Thus the arithmetic fulfills the conditions of the already implemented generic record shape. This audit does not instantiate or typecheck a new SideWindowCertV term.

Root independently checked all234×64×2 branch/corner combinations (29,952) and the hv2 coefficient identities in `batch6_caps_independent_vertex_v1.json`. That independent check agrees with the present, stronger rectangular linear-bound derivation. It is exact domain arithmetic, not new cascade traces or compiler acceptance.

## What forces the witness, including the transition plane

[P; PROVISIONAL: covering] All denominators are positive. The two existing window widths satisfy the exact identities

```
7/g4 − 49/g6   =  7*h1/(g4*g6)
119/g6 − 17/g4 = −17*h1/(g4*g6).
```

Hence the sign of the already identified h1 plane forces which of these two recorded window orderings is valid. The other gap and[1,7] inequalities hold uniformly on the hull. On the positive side, R=49/g6 is therefore clear for all seven readings. On the negative side, R=17/g4 is clear for all seven. At h1=0 both windows reduce to closed singleton windows and both supplied points are clear; no positive slack or generic-position hypothesis is needed.

The failure of the rival chosen endpoint also has an exact explanation throughout these domains:

- If h1<0, at R=49/g6 the reading g4 satisfies **7<g4*R<9**, so it is in its lap1 open bad zone. The lower strict inequality is h1<0; the upper follows from the hull bound `49*g4−9*g6≤−4587/64<0`.
- If h1>0, at R=17/g4 the top reading satisfies **119<g6*R<121**, so it is in its lap15 open bad zone. The lower strict inequality is h1>0; the upper follows from `17*g6−121*g4≤−29/4<0`.

`CarveExclusionCerts.inWay_of_zone:115` is the existing arithmetic interface for these strict bad zones. This explains a real displacement/obstruction switch between the two recorded candidate witnesses, not merely an observed cap-failure rate. It does not assert that these are the only possible isolated points, or that every cascade must visit the blocked rival endpoint.

All234 leaves have a strict negative-to-positive h1 range, recorded individually; their global extrema are−7/64 and7/64. The same paired h1 mechanism applies to every one. A constant temporal point or one of these two unsplit window patterns need not survive the whole straddling box; the two conditional variable windows do. The bounded constant-form decomposition's `caps` output does not prove that every possible constant certificate is impossible, and no such impossibility claim is made.

## Full-domain cascade consequence versus trace evidence

[TREE/P; PROVISIONAL: covering] Existing `sideWindowCertV_window:1230` proves1≤X≤Y≤7; `sideWindowCertV_clear:1252` proves all readings clear at X/8; `sideWindowCertV_noCarve:1285` supplies NoCarve. The proof bodies consume the same hv inequalities audited above and the existing `clearAt_R_iff` gap characterization (CarveExclusionCerts:95).

For any actual positive distinct-speed arrangement whose d_min-normalized readings lie in a stored leaf, these conditions supply a clear point in W0. The existing `FilterAssembly.cascadeLandsBelow17_of_clearPoint:783` normalizes the disparity image and proves the cascade landing consequence from that point; its no-overshoot machinery ensures the actual first landing is no later than the supplied clear point. This is the source-backed forcing connection to the cascade for **all points of the leaf's continuous domain**, rather than an inference from one representative evaluation. It inherits the existing **[PROVISIONAL: counting tool]** where the supplied isolation bounds a finite run; the claim supported is finiteness before that supplied isolation, not a new existence shape.

The domain certificate does not identify the complete setter word, intermediate stops, or whether the actual first landing equals49/g6 or17/g4. The JSON explicitly records those as **not established over the entire leaf**. No points were invented to fill that distinction. The available `frontier_type_nbhd_cascade_v1_*.out` records aggregate6,000 perturbed evaluations per group, with float-generated starting perturbations followed by Fraction cascade evaluation; they lack a per-leaf234 identity join and complete stored words. They are historical contextual evidence only and are not credited as234 whole-domain traces.

## What was already proved, and what integration is still separate

[TREE] E830's exact cycle identified the tie plane; E833's saved plane run certified290/290 at D64; E847 recorded the two identical side types. E993's later constant-form generator certified143 of377 original roots and left these234 caps records. The identity join and exact domains reconcile the later residue with that earlier complete plane-side certificate mechanism.

The current generic SideWindowCertV soundness source exists; the earlier statement “these plane leaves are already landed in BandCertDataExt” must still be interpreted carefully. The inspected named records in BandCertDataExt are the separate37–39 family. Their presence is not an actual current named discharger for these35–37 roots. This audit supplies exact domain/field evidence that the **existing** h1 types fit the current API; it creates no new record, theorem, h2941 membership composition or integration edit, and does not assert absence across all differently named/historical sources.

Root's current SideWindowCert replay workitem remains queued in the saved snapshot; this agent ran no Lean and inspected no new axiom output. Source identity and exact arithmetic do not replace root's compiler/axiom replay. The234 leaves are now understood at their stated retained-window/clear-point forcing level; complete actual cascade-word classification remains a different, unclaimed result.

This is a finite reconciliation of the fixed234 stored domains only. It does not prove the original D1/root census covers all normalized arrangements, repair the known25–29 omitted union, finish41–43 generation, or close BandCertData6/TailBelow17. No new population or sweep is proposed.
