# Batch 2: Strip49 and TailWidth generated certificate linkage, v1

Rules: 8, 13, 15, 17, 18, 20, 22. Bounded source/data audit on 2026-12-01; no Lean invocation, certificate generation, arrangement search, active source edit or commit. Root owns clean replay. All covering claims below are existing **[PROVISIONAL: covering]** steps supporting the tail route.

## Result and extent

[TREE] Existing soundness proofs do account for arbitrary real coordinates within a root, both halves at every split, every root tuple in a slice, and every slice index 1–26. These are implemented reductions, not newly proposed obligations. Generated theorem sources use `by decide +kernel`, replacing the older `native_decide` gates. This audit checked their structural linkage and exact recorded domains; it did not evaluate the code checkers or replay those Lean declarations. Source structure plus a printed assertion is not a newly validated certificate.

[TREE] All 9,595 current generated Lean sources in the five families were parsed and hashed, with zero added/removed baseline paths and zero differing source hashes. The only family with incomplete recorded source generation/aggregation is the already recorded cap51 extraction/assembly state: slice02 has no manifest or certificate source; slice20 alone has an aggregate. Missing cap51 outputs are a reproducibility/completion issue, not a counterexample to the mathematical conditional lemmas. No new exception to isolation was found or tested.

| Family | Ordinary chunks | Cut roots | Cut subtree sources | Aggregate slices | Root indices represented / expected |
|---|---:|---:|---:|---:|---:|
| Strip49 | 4,599 | 373 | 1,093 | 26 | 142,506 / 142,506 |
| cap17 | 235 | 27 | 61 | 26 | 142,506 / 142,506 |
| cap51 | 2,999 | 134 | 394 | 1 | 122,031 / 142,506 |
| twofast | 65 | 0 | 0 | 26 | 142,506 / 142,506 |
| threefast | 44 | 0 | 0 | 26 | 142,506 / 142,506 |

The family totals include aggregate sources: 5,718; 322; 3,394; 91; 70 respectively. In particular, 3,394 cap51 sources do **not** indicate concurrent additions: the earlier count of 3,000 omitted 394 cut-subtree sources. Exact baseline path-set comparison is empty in both directions. This corrects that preliminary counting interpretation.

## Exact domains and the continuous reduction already implemented

[TREE; PROVISIONAL: covering] `TailStrip49Cover.roots_cover` (line 341) takes `g 0 = 1`, `Monotone g`, and `g 5 ≤ 51`. It constructs indices `1 ≤ a ≤ b ≤ c ≤ d ≤ e ≤ 26` whose root contains all five unpinned slow coordinates. Its floor-index construction and `center_mem` cover all real coordinates, including closed boundaries; this is not sampling integer readings. The scale `8388608` is exact dyadic arithmetic used for certificate faces, not a restriction that the arrangement itself is dyadic. Sorted reading equalities are allowed; these are normalized absolute disparities, so positivity/distinctness of original speeds does not require all seven absolute disparities to differ.

`TailStrip49CertCode.rootTuples` (72–76) enumerates precisely those tuples. Per fixed `a`, there are `binomial(30-a,4)` roots; total 142,506. `mem_rootTuples` (TailStrip49Cert:256) connects mathematical sorted indices to that list. `codeChunkOK` (CertCode:79–81) checks the dropped/taken list has the same length as the codes before zipping, so truncating `zip` cannot silently discharge an omitted root.

[TREE; PROVISIONAL: covering] `BoxOK` (TailStrip49Cert:275) quantifies every real `g` in a box with pin1. `boxOK_split` (278) proves the actual widest-coordinate left/right children cover every such `g`, by comparison with their shared closed midpoint. Other coordinates are preserved. `checkCode_sound` (301) inducts on decoder depth: even codes must pass the two-cell leaf test; odd codes must pass **both** child tests. A depth-zero code fails. `boxAt_split` (320) extends this to externally cut subtrees. This split is coordinatewise binary partition, unlike the previously audited defective [25,29) diagonal child union.

[TREE; PROVISIONAL: covering] `pairN_sound` (151) proves the decoded leaf cells slow-clear and their last-rate blocker intervals disjoint. The bounded lap scan is justified by `blockers_mem` (52), which derives bounds for every real obstruction lap; its soundness is not inferred from a generator's observed laps. `CellPairFor` (TailStrip49Cover:222) means two cells each clear for all six slow readings, with no common blocker for **every** last reading `x` satisfying `49 ≤ x`, `g 5 ≤ x`, `x ≤ 51`. `CellPairFor.bandClearPoint` (229) chooses whichever cell is unblocked at the actual last reading. It does not claim either particular cell survives every last reading.

[TREE; PROVISIONAL: covering] `WidthOK copies cap den` (TailWidthCert:43) quantifies real `g` in the box, pin1, monotonicity, padded initial slots exactly1 and `g 5 ≤ cap`. Its conclusion is a cell in `[1,7]` or `[9,15]`, of width at least `1/den`, clear for all readings except index6 throughout the cell. In `widthLeafOK` (TailWidthCertCode:70), the first leaf kind proves no admissible tuple exists because a pinned slot's lower face exceeds1; the second proves emptiness because the last slow lower face exceeds cap. These are justified vacuous cases, not unexplained discarded arrangements. The third checks slow-clear and width in `workBox`, whose upper faces are clipped by the actual cap/pins. `widthLeafOK_sound` (TailWidthCert:63) establishes each case, and `widthOK_split`/`checkWCode_sound` (110/134) prove the same full binary continuous reduction. The decoder accepts arbitrary Nat codes only after their semantic tests pass; the Python producer is not a proof assumption.

## Leaf → root → slice → actual consumer

[TREE] Strip49: generated `codeChunkOK` assertions feed `seg_of_codeChunk` (TailStrip49Cert:330). Cut assertions feed `checkCode_sound`, `boxAt_split`, then `seg_one` (344), whose singleton list identity is separately checked. `seg_join` (350) requires exact index adjacency `s' = s+n`; `slice_of_seg` (361) requires that the segment length reaches the root list length. Every one of the 26 current aggregate sources imports and references every corresponding generated theorem, ends at the expected root count, and contains the whole-slice `decide +kernel` length gate. `TailStrip49Kernel.allSlices` (47) dispatches all indices1–26. `cells_kernel` (53) applies the continuous root reduction. `bandClearPoint_kernel` (57) adds `49 ≤ g 6 ≤ 51`; the unsorted version sorts and transports the witness (63).

[TREE; PROVISIONAL: covering] `TailStrip49Kernel.tailStrip49_lands` (93) normalizes an actual arrangement's disparities by its positive d_min, obtains pin1, bounds each reading by51, uses the clear point, then calls the existing `cascadeLandsBelow17_of_clearPoint`. This is an actual cascade consumer link, not a freestanding grid artifact. `tailBelow17_of_above51` (123) splits at a disparity above `51*m`: the bounded branch uses the strip proof; the above51 branch remains an explicit `above` hypothesis. The strip certificate does not prove that hypothesis.

[TREE] Width sources feed `wseg_of_chunk` (TailWidthCert:188), cut paths feed specialized soundness and `boxAtW_split` (151), and `wseg_one`/`wseg_join`/`wslice_of_seg` (205/212/224) perform the same exact root-index accounting. `widthCells_of_slices` (234) applies `roots_cover` for `cap ≤ 51`. Current cap17/twofast/threefast aggregate imports, theorem references, final root counts and length gates all match; cap51 only has Slice20.

[TREE; PROVISIONAL: covering] The current consumer statements are:

| Consumer | Pin/order premises, plus exact sector | Certificate parameters |
|---|---|---|
| TailSlowWidthKernel.bandClearPoint_of_slow_cap17_kernel | `g 0=1`, monotone, `g 5≤17`, `50≤g 6` | copies0, cap17, den25 |
| TailSlowWidthKernel.bandClearPoint_of_slow_cap51_kernel | pin/order, `g 5≤51`, `128≤g 6` | copies0, cap51, den64 |
| TailTwoFastKernel.bandClearPoint_of_twoFast_kernel | pin/order, `g 4≤17`, `40≤g 5` | copies1, cap17, den10, with padded `f=[1,1,g1,g2,g3,g4,g6]` |
| TailTwoFastKernel.bandClearPoint_of_threeFast_kernel | pin/order, `g 3≤17`, `0<g 4`, `8/g 5+2/g 4≤1/6` | copies2, cap17, den6, with padded `f=[1,1,1,g1,g2,g3,g6]` |

[TREE; PROVISIONAL: covering] The single-fast sectors use `bandClearPoint_of_retained_cell` (249): the retained width implies `g 6*(U-L)≥2`, contradicting a common open bad-lap blocker. Two/three-fast sectors use existing `FastGaps` pair/triple lemmas on that retained cell. The ge60 corollary of the three-fast result is already written. These are domain-wide displacement/clear-point statements, conditional on their generated certificates, not point experiments.

[TREE] `TailTwoFastKernel.bandClearPoint_above51_of_retained_residual_kernel` explicitly dispatches through the four sectors and the existing narrow-core theorem; the remaining normalized tuple is handed to its **residual hypothesis**, including the negations of those sectors. Thus complete certificate replay would pay these sectors, not close the residual automatically. Current direct imports: TailDispatchRebuilt imports TailStrip49Kernel; TailTwoFastKernel imports TailSlowWidthKernel. No other current Fresh module directly imports the two width kernel consumer modules. TailDispatchRebuilt imports the older TailTwoFast/native route, mentions kernel variants in comments, and retains its slots; its previously audited slot-signature defect is not repaired by the existence of these correctly restricted kernel sector lemmas. Do not credit a comment as completed wiring.

## Producers, rejection conditions and provenance

[TREE] `experiments/n8/tail_kernel_v1/extract_width_v1.py` is the available width producer. Its exact-integer box arithmetic, bound codes, split-bit encoding and recursion mirror the Lean decoders. `emit` (183) accepts a checked leaf or recursively requires both children; depth32 exhaustion returns failure. `cut_root` (219) partitions an oversized code into both descendants and records Bool paths; oversize is a file-size issue, not an omitted mathematical domain. The producer enumerates the complete root list (239), records `fails` (256), emits ordinary `wChunkOK` or cut `checkWCode ... 40` assertions (315/333), and writes its manifest (343). All 103 existing width manifests have empty fails lists. That is a producer report; successful Lean checker replay remains the authoritative acceptance test.

[TREE] Existing `assemble_slices_v1.py` reads manifests (63), skips missing manifests or nonempty fails (68), composes cuts using `boxAtW_split` (41), joins exact segments (114), and ends with `wslice_of_seg ... (by decide +kernel)` (119). The proof types reject a metadata mistake rather than assuming Python coverage. The structural check independently reconstructed each root-index interval and each cut's complete prefix-free binary frontier using exact Fraction Kraft sums. It also checked manifest parameters, source-file sets, theorem names, regular counts, cut tuple/path/code literals, aggregate imports/references and endpoints. It does not independently parse/typecheck every generated proof expression or evaluate any internal code tree; no such claim follows from its empty issue list.

[OWED provenance] The compact Strip49 producer was not located by the bounded current Python/shell source search. Existing `experiments/lean_review/kernel_cost_v1/cert/{CertDefs,CertL,ExtractL,Big}.lean` documents an older literal `CertL` extractor, with native extraction and kernel-checked emitted data, not the current compact-code emitter. The current compact decoder and soundness proof are present and independently checkable, so missing producer provenance is not a missing logical assumption. `TailStrip49CertCode:7` points in prose to nonexistent `Fresh.TailStrip49CodeSound`; the actual proof is `Fresh.TailStrip49Cert.checkCode_sound`. No import uses that stale name.

## cap51 completion state, explained

[TREE] Reuses `cap51_source_reconciliation_v1.md` and its manifest audit. Slice02's missing 20,475 roots explain exactly `142506−122031`; no partial slice coverage is silently counted as universal. The other 25 manifests and all their 3,393 data sources are present and mutually consistent. Of the 25 absent aggregates, 24 have those recorded inputs; Slice02 lacks both extraction manifest and aggregate. Existing assembler machinery supplies the intended linkage when authorized work completes; this audit did not run it.

[OWED replay/completion] TailSlowWidthKernel imports **all26** cap51 aggregates, so its current whole-module clean replay is blocked by these missing sources, including the cap17 theorem sharing that file. TailTwoFastKernel imports that module and inherits that current source-assembly dependency, despite its own twofast/threefast certificates being complete structurally. This is a module packaging dependency, not a mathematical premise of the standalone two/three-fast cell arguments. Existing native versions remain separately present; their trust boundary is not erased by unreplayed replacement source.

The feature separating cap51 is incomplete extraction/aggregation, not a decoder exception: its present records pass the same structural checks as the other width families. Why the orchestration can wait indefinitely is partially understood from the older pipeline's unpadded `_2.json` wait versus producer's `_02.json`; the recorded v4 script instead waits for the worker PID. The reason the currently recorded extractor takes its observed time, including concurrent extractor effects, remains **not understood**; no performance/search sweep was run or proposed. No cascade witness is owed for a missing build artifact. No failed certificate code was discovered in this audit.

## Evidence and remaining bounded replay tasks

- `batch2_strip_tailwidth_structural_v1.py` and `.json`: reproducible read-only structural checks, complete per-source hashes and assertion roles, per-slice intervals, cut frontiers, manifest hashes and baseline set comparison. Run from repository root with `python3`; no certificate generation/checker evaluation or Lean invocation occurs.
- `batch2_strip_tailwidth_source_evidence_v1.json`: hashes/mtimes of 16 decoder, soundness, kernel-consumer and available producer sources; no differing baseline hashes among recorded baseline inputs.
- Parent clean-replay ledger must validate generated assertions and semantic theorem axioms under fresh dependencies. This report adds no compiled successes. Prior active/mtime-skipping build scripts are not audit replay evidence.
- Parent must preserve the cap51 missing-aggregate and extraction status until the authorized producer/assembler work actually supplies those exact sources, then replay the width consumers and their axioms. Completing those artifacts does not discharge `largeSlow`, `residual`, `above`, or the separately audited dispatch slots.

Initial structural harness execution failed from using a cut tree's `path` field as a filesystem path; report-only harness key corrected to `tree_path`, then the full check completed. This is a harness repair, not a Lean/certificate failure. A shell attempt using unavailable `python` was rerun with `python3`. No proof sources changed.
