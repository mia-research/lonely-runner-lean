# cap51 aggregate-source reconciliation — 1 December 2026

Rules: 13, 17, 18, 20, 22. Scoped status: read-only source/manifests/history/process reconciliation, not extraction, regeneration or Lean replay. No active proof file, process, pipeline or build was modified. The audit's own broad auxiliary filename search was stopped after about one minute; its partial result is not a complete disk recovery search.

## Disposition of the 25 missing imports

The 25 missing `Fresh.TailW.cap51.SliceNN` source imports are **unfinished aggregate generation**, not evidence that all their certificate data are lost. Exactly one aggregate exists, `Slice20.lean`. The 25 manifests cover slices01 and03–26; manifest02 is absent. Thus24 missing aggregates have their complete recorded manifest inputs present, while missing Slice02 additionally lacks its completed extraction manifest. They are not renamed to the S..C/S..R..P files: those are the certificate inputs from which an aggregate is assembled.

A query of the complete current source census's lexical declaration index for `%cap51%slice%` finds only `cap51_slice20` in Slice20.lean (`cap51_declaration_name_search_v1.json`). No differently located source declaration under that expected naming pattern was found. This is a lexical name search, not a Lean name-resolution proof or an assertion that no equivalent theorem under any other name exists.

Read-only reconciliation of every existing cap51 manifest found:

- 122,031 recorded roots and10,465,175 recorded leaves; this is142,506 total roots minus slice02's20,475 roots.
- 3,393 referenced certificate sources:2,999 regular S..C chunks plus394 cut-subtree S..R..P sources. Every referenced source is present. “2,999 chunk sources” omits the separate cut-subtree files; it is not the total number of generated certificate sources.
- All25 manifests declare zero extraction failures. Each start/count sequence is contiguous from0 to its recorded root count. Every named theorem occurs in its referenced source; every manifest's cut code occurs verbatim in its referenced source.
- No cap51 Lean source hash differs from the root census baseline. The only Lean file outside the manifests' certificate input lists is the expected aggregate Slice20.lean.

These are structural/data-integrity checks. They do not certify the emitted codes in Lean, prove that an extractor's numerical claim is correct, or complete the universal proof. Applicable existing retained-cell claims remain [PROVISIONAL: covering]. Full details and hashes are in `cap51_manifest_reconciliation_v1.json` and `cap51_evidence_manifest_v1.json`; the reproducible read-only checker is `cap51_reconcile_v1.py`.

## Producer and pipeline evidence

`experiments/n8/tail_kernel_v1/extract_width_v1.py:249–261` computes all root codes before emitting files; `:263–342` partitions/emits regular chunks and cut subtrees; `:343–344` finally writes the zero-padded `manifest_cap51_02.json`. A zero-byte slice02 log therefore does not establish inactivity or failure: its only normal progress print is after manifest emission (`:345–346`). Process existence does not prove eventual completion either.

`assemble_slices_v1.py:62–75` reads each zero-padded manifest and rejects absent/failed slices, `:77–123` composes their imported chunk facts using segment joins and cut-tree splits, and `:124–130` writes SliceNN.lean then returns failure if any slice was missing. This is an existing assembly program; no new proof architecture is required merely to explain the filenames. It could emit aggregates for the24 completed slices whose aggregate is absent, but doing so was deliberately outside this read-only assignment. Its current output has not been regenerated or kernel-tested here.

`cap51_resume_v4.sh:10–20` starts slice02 extraction, runs the3,385-job partial compile batch, then waits for that extractor. Only its later phase4 at `:22–28` invokes aggregate assembly and full job construction; the kernel files/gate come afterward. At06:46 UTC on1 December, process inspection found this resume shell and its compiler active, along with its slice02 extractor and a second older slice02 extractor targeting the same directory. The partial build ledger snapshot had3,103 rows for2,669 distinct source paths, all recorded rc=0/bad=0. Repeated rows are why row count is not a count of independently checked files. The current batch progressed from S04C0217 toS04C0220 during this audit. This is historical live-build evidence against existing dependencies, not our fresh dependency-hashed replay.

The absence of aggregate outputs is consistent with phase4 not having run; no `assemble_cap51_v1.log`, final cap51 jobfile or completion marker was present at inspection. Neither live extractor was stopped or altered. Why there are two concurrent long-running extractors, and the exact cause of their prolonged extraction, remain **not understood** by this bounded audit; E991 supplies a historical contention/BLOCKED-root explanation, but it has not been independently established for the current processes. No new performance sweep is proposed.

## A separate, exact orchestration exception

`cap51_pipeline_v1.sh:7` waits for `manifest_cap51_2.json`, without a leading zero. The actual producer at `extract_width_v1.py:343` writes `manifest_cap51_02.json`. The older waiting pipeline therefore cannot be released by the producer's normally named output alone. This filename mismatch is understood: its distinguishing feature is the unpadded consumer path, its forced effect is a false file-existence test even after a normally named manifest appears, and it is an orchestration mechanism, not failed mathematical clearance. The v4 resume uses `wait $EXTRACT_PID` instead and avoids that particular filename condition. The older script also does not check compile_batch's status before writing its DONE marker (`:13–14`), so that marker alone would not be a sufficient success certificate.

This audit did not fix or relaunch either pipeline because the assignment excludes active pipeline mutations. The missing manifest02 is not explained away by the filename bug: it is independently absent, with extraction processes still present.

## Historical recovery and prior claims

All21 distinct local ref-tip trees across the root and nested repositories were searched for cap51 paths and TailW slice paths; no cap51 aggregate source appeared. The root tip tree includes the cap51 resume/pipeline/job/build ledgers and the other families'78 aggregates, which reinforces the distinction between committed orchestration and current untracked cap51 generated data. Path-scoped `git log --all` in both repositories found no committed cap51 source subtree in reachable history. This is a reachable-ref/history search; unreachable objects, remote repositories and every possible external disk location were not audited. There is no basis here for calling the missing aggregates historically recovered or permanently lost.

Historical root commits403d2738,219a4301,5c030f60,8652d024,f5255a91,7fa92181,f9656163 and1ba1a8e6 document the existing extractor/cut/assembly machinery, the integer-string fix, completed three-family gates, and cap51 resume corrections. `docs/n8/RUNNING_LOG_order8_v1.md:23115–23129` (E991) explicitly says25/26 cap51 slices extracted, slice02 and the compile tail pending, and the kernel consumers **written, not yet compilable**. E993/E994 and the later summary at`:23412–23416` retain the resume chain. Therefore the missing imports are already-recorded completion work; they should not become fresh mathematical obligations or a request to duplicate the extraction campaign.

History evidence is preserved in `cap51_historical_tree_search_v1.json` and `cap51_history_evidence_v1.json`. Existing-source hashes, process observation and build counts are dated snapshots. Recheck live state before any later authorized mutation; do not interpret these snapshots as a promise of completion.

## Remaining audit work

Root retains clean Lean replay and proof-status reconciliation. Slice02 extraction completion,24 other aggregate emissions, all26 aggregate replays and both kernel-consumer/gate replays remain separate explicit statuses. The underlying3,393 current certificate sources remain in the per-file replay queue despite their manifest consistency. This report resolves their current provenance and source-generation boundary without claiming the missing sources are now present.
