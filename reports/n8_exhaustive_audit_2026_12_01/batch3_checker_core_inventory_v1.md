# Batch 3: complete checker-core source inventory, v1

Rules: 13, 17, 18, 20, 22. Source inventory and bounded linkage audit, 2026-12-01. No checker evaluation, Lean invocation, build, certificate generation, arrangement search or active proof edit. Root owns compiler replay and the shared SQLite ledger. Existing covering lemmas retain **[PROVISIONAL: covering]**, supporting the existing tail route.

## Complete closure inventory

[TREE] All **688** current local modules in the import closure of `Fresh.TailWidthCert` were read, hashed, indexed and given source-backed role dispositions. `Fresh.TailStrip49Cert` has a **686**-module subset; the only two additional modules are `Fresh.TailWidthCertCode` and `Fresh.TailWidthCert`. The closure has **2,441** local import edges and **11,778,541** bytes of source. All local imports in it resolve to current local source. Baseline hashes, imports against the saved graph, and a second source read at the end show **zero drift**. External Mathlib/Lean imports are listed explicitly rather than treated as locally audited source.

The complete per-file manifest is `batch3_checker_core_inventory_v1.json`; reproducible read-only extraction is `batch3_checker_core_inventory_v1.py`. For every source it records path, content hash, baseline hash, size/mtime, strip-versus-width membership, actual import tokens and direct importing modules, comment/header evidence, lexical declaration kinds/names/statements/locations, mixed content roles with declaration evidence, computational occurrences, source trust candidates, and census binary metadata. The declaration index has 6,485 theorem and 460 lemma declarations, 1,181 definitions, 15 structures, 25 instances, 8 inductives and 1 abbreviation. These are **source declaration counts**, not elaborated declaration exports or checked proofs. Namespaces/anonymous instances and local source syntax are not a substitute for root's compiler declaration export.

Role classification is explicitly content-based and mechanical for the broad closure: mathematical declaration names, signatures and headers distinguish cascade, arrangement/isolation, AP/grid/scale, flank/window/cell, packet/block/transport, integer/residue development, and definitions/specifications; roles can overlap. Ten central modules additionally have directly reviewed semantic roles below. This is complete source accounting, not a claim that the proof bodies of all 6,945 theorem/lemma declarations received a new semantic correctness audit. The index preserves statements for subsequent bounded review.

The closure is much broader than the decoder itself because `TailStrip49Cover` imports `BandNoCarve` and `TailCoverComposition`; `BandNoCarve` imports `FilterAssemblyPerBoxV2` and `PinchCert`, while `TailCoverComposition` imports `CarveExclusionCerts`, which imports framework/cascade/taxonomy/filter/frontier modules. Their existing catalogue and lower-order imports bring in many proved arrangement types and 96 `Nv_*` ports. **Import necessity is not evidence that a particular checker soundness theorem uses every theorem in those modules.** No elaborated proof-term dependency graph was produced here.

## Central roles and actual checker/consumer links

| Source module | Actual role and concrete evidence |
|---|---|
| TailStrip49Compute | Exact Nat/Ratio faces, boxes, slow cells, blockers, widest split and Boolean checks; imports only Init. |
| TailStrip49CertCode | Decoder `checkCode`, external paths `boxAt`, `rootTuples`, length-aligned `codeChunkOK` (55–81). |
| TailStrip49Cover | `slow_sound` (122), `CellPairFor` (222), root reduction `roots_cover` (341), retained-width soundness and conditional checked-to-cascade statements. |
| TailStrip49Cert | `blockers_mem` (52), `pairN_sound` (151), `checkCode_sound` (301), split/root/slice semantic bookkeeping and `cells_of_slices` (370). |
| TailWidthCertCode | `workBox` (46), pad/cap-empty/width leaf cases (70), `checkWCode` (79), length-aligned `wChunkOK` (90). |
| TailWidthCert | `WidthOK` (43), leaf/split/code soundness, `WSeg` composition, `widthCells_of_slices` (234), `bandClearPoint_of_retained_cell` (249). |
| TailCoverComposition | `tailCell_blocked_iff` (9) proves the single-lap characterization; retained-cell append and ladder variants. |
| BandNoCarve | Defines the actual `BandClearPoint` predicate (37), plus certificate classes and conditional band assembly. Its other assembly inputs are not assumed by the mere definition of clear point. |
| Framework | Arrangement, positive disparity, isolation, distance-to-integer and reading definitions. |
| Cascade | Movement and clearance arithmetic, disparity properties and cascade/isolation links used by the semantic layer. |

[TREE; PROVISIONAL: covering] The decoder soundness claims are **implications from a passing code**, valid for arbitrary real coordinates in the box. Strip `BoxOK` requires in-box and `g 0=1`; its two cells are slow-clear, and cannot both be blocked by any last rate `49≤x≤51` with `g 5≤x`. Width `WidthOK copies cap den` additionally takes monotonicity, fixed padded slots and `g 5≤cap`, yielding a slow-clear retained cell of width at least `1/den`. `checkWCode_sound` requires `1≤cap` and `0<den`. The closed left/right halves cover all points, including their midpoint, and both branches are required. Root enumeration, index-aligned joins and whole-slice length gates are already implemented, as audited in Batch2. Their existing proofs should be reused.

[TREE; PROVISIONAL: covering] Actual local use is visible in bodies, not inferred from imports: `slow_sound` invokes per-face semantic bounds and handles pin1 through window gaps; `CellPairFor.bandClearPoint` invokes `clear_of_unblocked`; the latter uses `tailCell_blocked_iff` to rule out complete obstruction of a retained slow cell. `roots_cover` constructs floor-based sorted root indices for all real tuples satisfying pin/order/slow-cap51. `TailStrip49Cert.cells_of_slices` and `TailWidthCert.widthCells_of_slices` invoke those roots and `mem_rootTuples`; the width retained-cell consumer uses `clear_of_unblocked` and exact `g 6*(U-L)≥2` against the strict bad-lap inequalities. These proofs do not assume an all-code checker pass without an explicit hypothesis.

[TREE; PROVISIONAL: covering] Outside this import closure, the existing generated sources and outer consumers supply the intended certificates. Batch2's complete 9,595-source structural pass is credited, not repeated. The link is `codeChunkOK/wChunkOK` → `Seg/WSeg` → complete slices → `TailStrip49Kernel` / `TailSlowWidthKernel` / `TailTwoFastKernel`. The strip kernel normalizes actual disparities by positive d_min and calls `cascadeLandsBelow17_of_clearPoint`. The width sectors require pin/order plus cap17/fast≥50; cap51/fast≥128; twofast slow-index4≤17/fast-index5≥40; or threefast slow-index3≤17 and `8/g5+2/g4≤1/6`. The above51 residual and final above51-to-tail assembly remain explicit hypotheses in their corresponding outer theorem statements.

The cap51 missing aggregates are **outside the checker-core closure**: all 688 core sources exist. They block clean compilation of the width consumer module importing those aggregates; they are not missing mathematics in `checkWCode_sound` or an additional premise silently imposed on arrangements. Conversely, a complete core import inventory does not instantiate the generated all-slice hypotheses. See `batch2_strip_tailwidth_linkage_v1.md` for the exact present source counts, missing slice02 extraction/other aggregates, module packaging effect and current actual consumer imports.

## Computational gates and trust candidates

[TREE] `batch3_checker_core_gate_index_v1.json` lists **all 1,633 unmasked `decide` token occurrences**: 1,623 ordinary uses and 10 explicit `decide +kernel` occurrences. Ordinary uses include Boolean-definition applications, finite proposition proofs, and finite enumeration dispatch, so 1,623 is **not** a count of independent certificate checks. The ten explicit gates are all in existing lower-order port sources:

| Module suffix | Gate and location | Actual local use observed in source |
|---|---|---|
| Nv_OrderSixEightNativeN | `cert_ok`, 1100 | `lonely_8_box` invokes `tree_sound ... cert_ok`, 1104. |
| Nv_OrderSixSecFiveNativeK1LargeN | `tree_ok`, 159 | `s5k1_large_of tree_ok`, 552; `check_sound`, 484, handles tree semantics. |
| Nv_OrderSixSecFiveNativeK1MidN | `tree_ok`, 156 | `s5k1_large_of tree_ok`, 550; `check_sound`, 481. |
| Nv_OrderSixSecFiveNativeK1SmallN | `treeS_ok`, 431; `r5_ok1/2`, 549–550 | `chk6_sound ... treeS_ok`, 587, and two `key ... r5_ok*` invocations, 612–613, using `r5Leaf_sound`. |
| Nv_OrderSixSecFiveNativeK2N | `tree_ok`, 427 | `s5_large_of tree_ok`, 733; `check_sound`, 663. |
| Nv_OrderSixSecSevenNativeN | `check_orbits`, 554 | `orbit_hits_or_exc`, 557, unpacks the check for all `2≤n≤35`, positive residues below n and the stated gcd condition. |
| Nv_OrderSixSixRestN | `bigAll`, 262; `smallAll`, 316–317 | Bounds on E,c,δ,a are proved before unpacking these gates at534/559, then `region_sound` / `sum_sound` / `fold_sound` are invoked. |

These are existing source-level finite reductions and semantic consumers. They were not evaluated or replayed in this assignment. The bodies of the tree soundness and finite unpacking routines were inspected for the listed links; that does not establish an elaborated dependency from every lower-order gate to the tail checker.

The scanner masks **nested Lean comments and string contents** while preserving positions, then scans executable text. It found **zero** executable `native_decide`, `sorry`, `admit`, `axiom`, `unsafe`, `extern`, `implemented_by`, `#eval`, `#reduce`, `run_meta`, `run_elab` or `by_elab` candidates within this 688-module closure. Seventy-five raw suspicious-word lines are comments/strings and indexed separately. In particular, `Native*` / `Nv_*` filenames do not mean native-decide trust: these ten explicit finite gates use `decide +kernel`. Comments in the large PropEleven sources mentioning a residual `sorry` are masked prose, not a newly found source hole. No suspicious token was dismissed merely because its source claimed cleanliness.

This is a **lexical scoped result**, not an axiom-footprint proof. Lean/Mathlib, elaborator/tactic code, classical principles and pinned dependency binaries retain their existing trust boundary; root's fresh compilation and `#print axioms` must establish actual declarations/footprints. The scanner is not Lean's parser and makes no external-source cleanliness claim. Every recorded `#print axioms` command is a source command, not its successful execution output.

## Lower-order port provenance — separately requested check

[TREE] All **96** `Fresh.Nv_*` files in this closure have a `PORTED ... (imports renamed only) from ...` header, and all 96 named current original sources exist. The complete comparison is `batch3_nv_port_provenance_v1.json` with reproducible script of the same basename. For each pair, hashes of both original and port are linked to the census. All 96 original sources and all 96 ports match their baseline hashes.

**All 96 pairs are byte-identical after exactly this normalization:** remove the single initial PORTED comment line from the port; map only `import` module tokens from their complete 96-header-derived original names (`LonelyRunner.LRC.*`) to corresponding `Fresh.Nv_*` names. Preserve import order, other bytes, whitespace, comments, theorem statements and proof bodies. Four pairs need no import substitution after header removal; the remaining 92 differ only by the mapped import tokens. There are no missing provenance sources or current body differences under that declared normalization. This verifies the current-body “imports renamed only” claim; it does not establish historical port-commit identity or source correctness by compilation.

An initial comparison used `LRC.*` rather than the actual original import prefix `LonelyRunner.LRC.*`; the resulting differences were all import lines. Correcting the explicit module map resolved them. That was comparison-harness normalization, not original-source drift or new mathematical work.

[TREE] Existing lower-order results are concretely reused: `NativeOrders.clear_three/four/five/six/seven` converts the native `ExistenceAtN` theorems into the `distInt` language; `sixClear5_proved` and `sevenClear6_proved` (78/82) supply previously named lower-order inputs. `ProvedTypes.typesProved_isolation` actually invokes `Fresh.NativeOrders.sevenClear6_proved` in its one-free/block-split branches (47–48). This credits the already written lower-order proofs and their bridge. It is not a claim that `checkCode_sound` directly needs all those results; broad imported catalogue modules are retained separately from the core use chain.

## Ordinary premises, packaging and replay status

Definitions of certificate classes, specifications, “STANDING: OWED” markers and theorem hypotheses are separately indexed from executable trust candidates. A `def ... : Prop` names a proposition; it is not an axiom or a proof of that proposition. A theorem accepting a passing-check hypothesis is a soundness lemma; the appropriate generated data instantiate it. Similarly, inherited assembly definitions such as `BandCertData`, `M4BoxNoCarvePinned`, `ChainBoxSoundPinned` or `TailBelow17` do not become assumptions of every theorem in the import environment. Actual proof use must be established per declaration. This audit does not convert old comments or conditional statements into newly missing mathematics.

Census `.olean` presence and source-newer flags are recorded as **binary provenance metadata only**. They are neither clean-replay results nor ordinary mathematical premises. All 688 modules have source dispositions; required fresh replay/axiom verification remains root-owned. The lexical source index, 96-port equality and prior generated-family structural pass are completed bounded checks, while acceptance of the code assertions, full dependency replay and universal assembly remain their separately tracked work.

No failed checker or arrangement exception was discovered. The only mismatches encountered were understood harness-level ones: actual original module prefix in the port comparator, and expensive repeated line splitting in the report scanner (cached line array in the final script). They change neither proof data nor the cascade mechanism. No new search or population was proposed.
