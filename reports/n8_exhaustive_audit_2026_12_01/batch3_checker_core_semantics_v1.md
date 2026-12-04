Rules: 13, 17, 18, 20, 22.

# Batch 3: checker core semantics — source audit v1

The existing checker core already proves a real-parameter root reduction, certificate-tree soundness, and the transfer from accepted certificates to retained cells or strip isolation. Its 686/688-module footprint is an import closure, not a list of 686/688 ordinary mathematical premises. Concrete certificate acceptance and complete slice assembly are separate from the generic soundness proofs. This report records source inspection; it does not certify a new replay or universal n=8 closure.

## Evidence and scope

`batch3_checker_core_source_statements_v1.json` records source hashes, full statements/bodies and explicit source-name occurrences for 161 declarations in 14 current source files. All 14 hashes match the dated inventory; the three core modules have no lexical risk flags. This is bounded actual-body inspection, not an environment-resolved declaration dependency export. `batch3_checker_core_import_roles_v1.json` records the full baseline Fresh-local import closures and witness import paths. Both were produced by `batch3_checker_core_evidence_v1.py`. External library dependencies are outside these closure counts. No proof file was changed, no generator executed, no compiler/build or binary probe run by this auditor. Root's controlled replay and any artifact probes are reported separately.

The core sources are `LonelyRunnerFresh/Fresh/TailStrip49Cover.lean`, `TailStrip49Cert.lean`, and `TailWidthCert.lean`. Line references below are declaration starts in those hashed sources; helper paths are in the same Fresh directory. Existing batch-2 landing work, historical route reconciliation and cap51 reconciliation are reused, rather than replaced by a new research route.

## Why 686 and 688 imports?

| Source root (including itself) | Fresh-local closure | What it adds |
|---|---:|---|
| TailStrip49Cover | 684 | Imports TailStrip49Compute, BandNoCarve, TailCoverComposition |
| TailStrip49Cert | 686 | Cover closure plus Cert itself and TailStrip49CertCode |
| TailWidthCert | 688 | Cert closure plus Width itself and TailWidthCertCode |

BandNoCarve alone has 681 modules in its closure; TailCoverComposition has 676. CarveExclusionCerts has 675, FilterSkeleton 673, ShapeRoot 671, CatalogueCoalescence 669. These broad assembly/catalogue imports explain the bulk of the footprint. One saved shortest witness path is:

`TailWidthCert → TailStrip49Cert → TailStrip49Cover → BandNoCarve → PinchCert → FilterSkeleton → CatalogueCoalescence → ArrangementTypesOct26 → ProvedTypesR → ProvedTypes → NativeOrders → Nv_RealSevenN → Nv_OrderSevenN`.

The closure contains 96 `Nv_` modules. This is positive evidence of existing lower-order results in the imported development, not evidence that each is a premise of a checker theorem. Conversely, this source audit does not prove imports removable: exact elaborated constant dependencies, including tactic-generated references, require the separately controlled export/replay. A reference binary export would describe that artifact and must retain its own hashes; it would not establish current-source replay.

## Existing real-domain reduction and strip soundness

All covering claims in this section are audited under **[PROVISIONAL: covering]**.

| Declaration | Ordinary premises and conclusion | Actual source mechanism |
|---|---|---|
| Cover.roots_cover:341 | `g : Fin 7 → ℝ`, `g 0=1`, Monotone g, `g 5≤51` → sorted natural root tuple `1≤a≤b≤c≤d≤e≤26` containing g | Floor-based clipped coordinate index and its monotonicity; actual real values, including closed boundary faces |
| Cover.of_checkFirstWith:362 | All 26 outer checks accept, same domain, and caller's accepted-leaf soundness → arbitrary P | roots_cover + coverWith_sound:276 + exact midpoint splitting |
| Cover.slow_sound:122 | slowCheck=true, actual inBox, pin=1 → in-band cell and clearance of every reader except index6 throughout cell | window_sound:67, face_sound:89, clearAt_R_iff |
| Cover.CellPairFor:222 / bandClearPoint:229 | Two in-band slow-clear cells, no permitted fast rate blocks both; sorted fast rate in [49,51] → BandClearPoint | Select a cell not blocked and call clear_of_unblocked:20 |
| Cover.bandClearPoint_of_check:528 | All strip checks accept, pin, monotone, `49≤g6≤51` → BandClearPoint | Root reduction, pair checking and continuous blocker soundness |
| Cover.tailStrip49_lands_of_check:564 | stripCheck, IsArrangement, IsDmin, some disparity≥49m and all≤51m → CascadeLandsBelow17 | Normalize by positive m, sort seven readers, transfer clear point to physical cascade bridge |

`inBox` (Cover:43) constrains scaled coordinates g1 through g5; pin g0 and final g6 are separate. Thus root totality does not need an upper bound on g6. It already accounts for every real point in the stated five-coordinate domain, using the 142,506 sorted five-tuples (combinations with repetition from26 centers), not just grid sample points. The source index is `min 26 floorNat((r+1)/2)` (Cover:303), and center_mem:316 proves containment including the endpoint51. This existing reduction must not be reported as work still to invent.

`BlocksCell` (Cover:13) is an *open* fast-rate blocker interval. `InBandCell` (Cover:17) means `1≤L≤U≤15` and `U≤7 ∨9≤L`. TailCoverComposition.tailCell_blocked_iff:9 identifies blocking of every point in a closed cell with a single strict bad-lap interval, for positive rate. Its proof uses near-integer geometry and a candidate opening at `(8j+1)/d`; it also covers singleton cells. Equality at a bad-zone boundary is clear, which explains the strict blocker inequalities. This is the same geometric mechanism for endpoint cases, not an unexplained exception.

## Certificate soundness: what is checked, and what is still a caller premise

The following accepted-certificate implications carry **[PROVISIONAL: covering]** for the continuous domains they establish.

| Declaration | Caller owes | What the body already proves |
|---|---|---|
| Cert.blockers_mem:52 | window check, actual blocking fast rate within the checked lower/upper limits and face bound | Every actual blocking lap lies in the computed narrow enumeration; no sampling assumption |
| Cert.pairN_sound:151 | pairCheckN=true, inBox, pin | CellPairFor, using slow_sound twice and narrow blockers_mem twice |
| Cert.checkCode_sound:301 | `checkCode d box code=true` | BoxOK box, by structural finite-depth code induction, leaf pairN_sound and closed midpoint split |
| Cert.chunkOK_mem:230 | chunkOK=true, tuple belongs to chunk | RootOK for that tuple; explicit length equality prevents zip truncation |
| Cert.seg_of_codeChunk:330, seg_join:350, slice_of_seg:361 | Checked code chunk, matching indices/lengths; adjacency of joined segments; full slice length | Correct BoxOK facts for exactly the indicated chunk, then the whole slice |
| Cert.cells_of_slices:370 | Every root in all26 slices is BoxOK; pin, monotone, g5≤51 | CellPairFor for arbitrary actual g in the stated domain, via roots_cover |

BoxOK (Cert:275) universally quantifies actual g in that box with pin, without demanding monotonicity at the leaf. Arbitrary decoded numerals are sound when checks pass; soundness does not assume extractor/search correctness. The generic theorem does not itself prove a concrete codeChunkOK assertion or allSlices. Those are real data-side obligations supplied by the existing generated consumers, subject to separate source availability/replay accounting.

TailStrip49Compute is Fresh-import-free. CertCode imports Compute; WidthCode imports CertCode. The original search's recursion depth32 and coded chunks' checker depth40 are finite certificate-tree parameters. They are not cascade move budgets, and no claim about bounded cascade displacement follows from them.

## Width semantics, clipping and padding

All retained-cell and final-clearance covering implications here are **[PROVISIONAL: covering]**.

WidthOK (Width:43) asserts a retained in-band cell of width≥1/den with all readers except6 clear throughout. Its input domain is actual inBox, pin g0=1, monotonicity, the first `copies` unpinned coordinates equal1, and g5≤cap. It intentionally provides no clearance of g6.

* Width.widthLeafOK_sound:63 needs cap≥1 and den>0. Leaf k0 rejects a box incompatible with an actual padded coordinate1; leaf k1 rejects a lower face beyond the actual cap; the remaining leaf decodes a cell and calls slow_sound and width_of_checked_cell:383. The workBox clipping preserves the actual g by the fixed-coordinate and cap premises. These empty leaves are explained contradictions in the domain, not discarded unexplained arrangements.
* Width.checkWCode_sound:134 proves WidthOK from a passing checker, cap≥1 and den>0. The split proof retains the same domain on both closed child boxes. Specializations at161/166/171/176 discharge these numeric side conditions for `(copies,cap,den)=(0,17,25),(0,51,64),(1,17,10),(2,17,6)`.
* Width.wseg_of_chunk:188, wseg_join:212 and wslice_of_seg:224 provide the analogous checked chunk/adjacent segment/full slice assembly; zip length is checked.
* Width.widthCells_of_slices:234 additionally needs cap≤51 and every root's WidthOK. Together with pin, monotone, fixed padding and g5≤cap it returns a retained cell for every real g in that domain, using roots_cover. This continuous-domain transfer is already proved.
* Width.bandClearPoint_of_retained_cell:249 additionally needs `g6≥2den`. If the whole cell were blocked, tailCell_blocked_iff would force `g6*(U−L)<2`; width≥1/den forces the reverse weak inequality. Therefore an unblocked point exists and clear_of_unblocked supplies full clearance. The strict-versus-weak contradiction covers equality at the threshold.

TailCoverComposition.tailCell_survives_of_width and tailCell_survives_of_lap are already available related results. The inspected Width proof calls clear_of_unblocked directly, then refutes BlocksCell by its strict endpoint inequalities; clear_of_unblocked itself uses tailCell_blocked_iff. Width does not explicitly call those two named survival theorems. Availability by import and actual call are distinct.

## Cascade and lower-order results: actual calls versus bundled imports

The main clearance arithmetic helper, CarveExclusionCerts.clearAt_R_iff:95, calls KTaxonomy.distInt_ge_eighth_iff:66 and FilterSkeleton.window_R_of_phase:66 / phase_of_window_R:78. It equates `distInt(ρ*(R/8))≥1/8` with an integer window `8j+1≤ρR≤8j+7`. The KTaxonomy lemma is the elementary rounded phase-gap equivalence; these FilterSkeleton helpers are scaling arithmetic. Their use is not a call to ShapeRoot completeness, despite the latter being bundled into the same import closure.

FilterAssembly.cascadeLandsBelow17_of_clearPoint:783 actually consumes IsArrangement, IsDmin, `1≤s≤15`, `s≤7∨9≤s`, and clearance of every normalized disparity at s/8. Its body:

1. Constructs physical Isolation at positive time `s/(8m)` from that clear point.
2. Calls Cascade.cascadeFixes_iff_isolation and KTaxonomy.exists_stabilizesAtMin_of_cascadeFixes, then stabilizes_norm/cascadeSeq_norm for scaling.
3. Calls FrontierFamilyCap.first_landing_le_lonely:86 to bound the first landing by the supplied lonely instant; uses cascadeSeq_mono/cascadeSeq_zero for its lower bound.
4. Calls FilterSkeleton.landing_window and the bound≤15 to place the landing in the first two windows.

This is genuine existing cascade transfer, not an assumed universal isolation. The strip theorem supplies its local clear-point premise. The body does not explicitly invoke a lower-order isolation theorem. Generic fixing/stabilization machinery is distinct from a universal n=8 fixing assumption.

NativeOrders.clear_three:36, clear_four:40, clear_five:44, clear_six:48 and clear_seven:52 are real positive-disparity isolation results imported through the proved-family development. They take positive disparity sets of cardinality≤2,3,4,5,6 respectively and supply positive times with clearance≥1/3,1/4,1/5,1/6,1/7, via the corresponding existenceAtN theorem and clear_of_existence:28. Their mathematical credit is retained. No explicit `clear_three` through `clear_seven` call occurs in the inspected checker bodies or the above bridge. This is a bounded source-use finding; implicit elaborated dependencies are not settled by source spelling alone.

## Existing load-bearing consumers and remaining checks

TailStrip49Kernel.allSlices:47 feeds cells_of_slices at cells_kernel:53, then bandClearPoint_kernel:57, unsorted:63, physical clearPoint:86 and lands:93. TailSlowWidthKernel.allSlicesCap17:77 and allSlicesCap51:88 feed widthCells_of_slices and bandClearPoint_of_retained_cell in the existing cap17/cap51 sector proofs at101/112. TailTwoFastKernel.allSlicesTwoFast:83 and allSlicesThreeFast:94 feed its padded retained-cell proofs and two/three-fast absorption (retained-cell theorem:137; sector proofs:171/194; separate two-fast gap helper:109).

These consumers already connect checker soundness to the intended strip/slow/two-fast sectors. They do not by themselves remove all residual-domain hypotheses. Prior cap51 reconciliation distinguishes complete chunk/manifests from missing aggregate sources; nothing here reclassifies absent aggregates as missing mathematics, assumes a live producer finished, or claims those consumers were rebuilt. The existing exact rank4/relation and integer-profile reductions, conditional append machinery and batch-2 landing consumers remain credited under their established hypotheses.

The unresolved verification is deliberately narrow: controlled source replay of the required imports/consumer assertions, exact elaborated dependencies if needed, and complete concrete slice availability/acceptance for each intended sector. Root has authorized a bounded prefix replay, not promised all686/688 modules in this batch. No additional research experiment, proof route, proof edit or new reduction is proposed by this report.
