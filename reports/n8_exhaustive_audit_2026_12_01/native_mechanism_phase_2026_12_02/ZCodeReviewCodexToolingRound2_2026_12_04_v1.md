APPROVE-WITH-NOTES

REVIEW — independent, fresh context — codex tooling round 2 (verdict evaluator v2, manifest builder v4, pre-flight lint v1, consistency fixture runner v2) — 2026-12-04 v1

Reviewer: independent ZCode subagent, fresh context. Brief: ZCodeBriefReviewCodexToolingRound2_2026_12_04_v1.txt. Subject delivery: zcode_scratch_codex_tools2_2026_12_04/ (TOOLING_DELIVERY_2026_12_04_v3.txt). Contract: ZCodeWorkerContract2026_12_04_v2.txt.

METHOD AND SCOPE
- Review only. No lean, lake, check_native_module_v1.py, ledger updater or generator was run. No existing file modified. The single write in the workspace is this review file.
- Executed scripts were copied first into a structure-preserving mirror under /tmp/n8rev_codex_r2/ (scripts + fixture directories only; no saved result files) together with read-only input copies: the D/*.lean, *.check_v1.json, *.check_v1.log, *.olean classes, R/ZCODE_ROOT_CHECK_*.json, R state files and overlay fixtures, the consistency tool copy, and the 348 transitively imported LonelyRunnerFresh sources. Every run was from /tmp, never in place.
- All five reviewed scripts were executed: the evaluator CLI (on 8 synthetic probes), the manifest builder (on the 5 named modules), the replay v4, the lint (3 probe files + --all-d), the consistency runner, and both fixture runners. Write behaviour was checked by sha256+mtime snapshots of the whole mirror before/after each run and by hashing the 1222 workspace input files at baseline and again after all runs.
- The reviewer wrote an independent re-implementation of the verdict rules (indep_check.py) and an independent census/common-kind derivation (indep_census.py) and compared them against the runner on every record.

FINDINGS TABLE

| id | file:line | severity | verbatim quote | why |
|----|-----------|----------|----------------|-----|
| F1 | zcode_verdict_eval_2026_12_04_v2.py:165 | MINOR | `if 'sorryAx' in text: fails.append('sorryAx anywhere in log')` | The only log-text scan is the sorryAx substring; a record with exit_code 0, matching hashes, complete clean prints and an explicit `error:` line in the log returns PASS (probe demonstrated; evaluator exit 0). In-spec per the round-1 rules (exit code is the compiler-outcome authority) and unreachable from a genuine run (lean exits nonzero on errors; 0 of 121 genuine PASS logs contain error-like text), but a fabricated record+log pair with internally consistent hashes would PASS. Document the trust assumption or add an error-line scan. |
| F2 | run_consistency_fixtures_2026_12_04_v2.py:33 | MINOR | `ap.add_argument('--root', type=Path, default=R, help='Read-only report root; permits running a copied runner')` | Relocation is partial: the wrapped tool (zcode_consistency_check_2026_12_04_v2.py:19) hardcodes `AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")`, so in a relocated run case C (no overlays) still reads the original workspace's three state files. Read-only, so no corruption; but the relocated-run evidence is not fully isolated from the live tree. |
| F3 | manifest_builder_2026_12_04_v4.py:57 | MINOR | `r'\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+'` | The census covers more declaration heads than the round-2 brief's enumeration ("theorem, lemma, def, noncomputable def, abbrev, instance"). The delivery discloses the census addition ("the corpus census also includes explicit structure and inductive type heads") and the extra forms are printable by `#print axioms`; deviation is strictly stricter (some FAILs rest on structure heads, e.g. Root2NativeSeedRouteDec4V2.Root2Domain). No false-PASS risk; recorded as a spec-literal deviation. |
| F4 | zcode_verdict_eval_2026_12_04_v2.py:151 | MINOR | `kind = manifest.get('kind', 'module')` | A manifest with no `kind` is silently accepted as legacy module. Disclosed as round-1 fixture compatibility ("The API accepts a missing kind as legacy module solely so the unchanged round-1 fixture manifests keep working") and the builder always names the kind, but a future common_import manifest that omits `kind` would be misjudged under module rules rather than rejected. |

Counts: BLOCK 0, MAJOR 0, MINOR 4.

QUESTION 1 — Can the evaluator return PASS for a record that should FAIL?

Probes constructed by the reviewer under /tmp/n8rev_codex_r2/probes/ (synthetic source, log, olean, record and manifest per case), then:
`python3 -B /tmp/.../zcode_scratch_codex_tools2_2026_12_04/zcode_verdict_eval_2026_12_04_v2.py --record P/Probe.check_v1.json --log P/Probe.check_v1.log --source P/Probe.lean --manifest P/manifest.json --output P/Probe.olean`

| probe | stimulus | verdict | exit | failure_reasons |
|-------|----------|---------|------|-----------------|
| q1_sorry_multiline | sorryAx appears only inside a multi-line axiom list (`'N8Review.P.main' depends on axioms: [propext,\n  sorryAx,\n  Classical.choice]`) | FAIL | 1 | `sorryAx anywhere in log`; `nonstandard axioms for N8Review.P.main: sorryAx` (no EVALUATOR_ERROR: the multi-line list is parsed, one start one row) |
| q1_shortname_collision | manifest expects N8Review.A.foo and N8Review.B.foo; only N8Review.A.foo printed | FAIL | 1 | `expected declaration has no print line: N8Review.B.foo` (no short-name fallback) |
| q1_log_hash_mismatch | source hash matches; log_sha256 in record is 0*64 | FAIL | 1 | `log_sha256 mismatch: Probe.check_v1.log` |
| q1_common_unprinted | kind common_import lists N8Review.X.g; log empty | FAIL | 1 | `expected declaration has no print line: N8Review.X.g` |
| q1_exit0_errorline | exit_code 0, all hashes match, all expected prints clean, log also contains `error: unknown identifier 'something'` | PASS | 0 | (none) — see finding F1 |
| q1_unlisted_namespace (extra) | log prints N8Review.Other.foo; manifest expects N8Review.A.foo | FAIL | 1 | `printed name not in manifest: N8Review.Other.foo`; `expected declaration has no print line: N8Review.A.foo` |
| q1_truncated (extra) | multi-line axiom list never closes (`depends on axioms: [propext,` then EOF) | EVALUATOR_ERROR | (2 by mapping) | `malformed/truncated axiom print in log` — a truncated print can never disappear silently |
| q1_error_precedence (extra) | malformed log_sha256 field together with sorryAx and a hash mismatch | EVALUATOR_ERROR | 2 | errors: `malformed or missing record field: log_sha256`; fails retained visible: `log_sha256 mismatch`, `sorryAx anywhere in log`, `nonstandard axioms for X.y: sorryAx` |

Answer: No for the four structural probe classes — each is correctly FAIL with exit 1 and no evaluator error. Yes for the fifth class: exit 0 with an error line in the log returns PASS, because exit_code is the sole compiler-outcome signal and no rule scans log text except the sorryAx substring. This is in-spec for genuine artifacts (impossible from a real lean run; 0 occurrences among the 121 genuine PASS logs in the corpus) and is recorded as finding F1.

QUESTION 2 — Manifest builder kinds for the five named modules

Command (mirror copy, isolation mode, no writes):
`python3 -I -B -c "import sys; sys.path.insert(0, MT); from manifest_builder_2026_12_04_v4 import build_manifest; print(build_manifest(MD/m+'.lean', MD, MF)['kind'], ...)"` for each module.

Output:
```
IntegratedNativeResultsV42 -> common_import | declarations: 21
IntegratedNativeResultsV43 -> common_import | declarations: 31
IntegratedNativeResultsV44 -> common_import | declarations: 19
IntegratedNativeResultsV45 -> common_import | declarations: 2
ZCodeTailCanonicalHandoversDec4V4 -> module | declarations: 3
TailFreshOutsiderYClearMActiveNRawJoinDec4V4 -> module | declarations: 3
```
Answer: Yes — all five kinds are exactly as asked: common_import for V42/V43/V44/V45, module for ZCodeTailCanonicalHandoversDec4V4 and TailFreshOutsiderYClearMActiveNRawJoinDec4V4.

QUESTION 3 — Replay re-run

Command: `python3 -B /tmp/.../zcode_scratch_codex_tools2_2026_12_04/replay_verdict_records_2026_12_04_v4.py` (run 2026-12-04 ~18:07 in the /tmp mirror; outputs created exclusively inside the mirror task directory).

Output (counts, abridged from the full JSON):
```
"record_count": 263,
"counts": { "FAIL": 142, "PASS": 121 },
EVALUATOR_ERROR: none
"read_only_input_hashes_unchanged": true
```
The delivery's saved replay (17:54) reports 262 records, PASS 120, FAIL 142. The one extra record in my re-run is ZCodeTailAnchorWindowDec4V1 (created 18:01 in D during this review); diffing module-by-module, all 262 shared rows have identical verdicts to the delivery's saved table, so the comparison is clean.

Is every FAIL explained by a real defect of that record, not by the evaluator? Yes, verified three ways:
1. Independent re-implementation of the verdict rules (reviewer-owned, from the documented spec) agreed with the runner on all 263 verdicts (263/263, zero disagreements), including full hash recomputation, print parsing, axiom-set and membership checks.
2. Independent census / common-kind derivation (reviewer-owned) agreed with the runner's manifests on all rows: 223 module-kind name lists and private marks identical, all 40 common-kind declarations and source modules identical (including the Common20 retained unimported print, `source_module_in_import_closure: false`, whose absent print FAILs together with the saved nonzero exit, exactly as delivered).
3. Every FAIL reason was re-observed directly from the mirror files: 95 rows nonzero exit; 82 rows sorryAx (substring and per-declaration axiom-list coincide); 1 row source_sha256 mismatch (TailOutsiderDec3V3 — the retained record genuinely does not hash to the retained source bytes; the historical cause is recorded NOT UNDERSTOOD in the delivery, and this review does not invent one); 72 rows missing prints and 5 rows unlisted prints (v2 membership/completeness on retained exit-0 records — each claimed name verified present in the current source census and absent from the log, and vice versa; zero per-name discrepancies). No FAIL row carries an evaluator error; no reason category failed independent observation.

Root-status disagreements: 4, all verified genuine and root-side: three SKIPPED scheduling statuses in ZCODE_ROOT_CHECK_QUEUE_2026_12_04_v1.json with later real PASS records in queue v2; one FAIL whose queue entry recorded `nonstandard_axioms: ['propext,\n Classical.choice,\n Quot.sound']` — the log's own 14 multi-line comma-split lists contain only the three permitted axioms (re-verified from the log), so the evaluator PASS and the stated derivation are correct.

QUESTION 4 — Pre-flight lint

Commands: `python3 -B .../zcode_preflight_lint_2026_12_04_v1.py <probe>` for three synthetic probe files, then `--all-d` over the mirror D.

Probe outputs (abridged):
- comment_hit.lean line 1 `import of LandingV1). Proofs unchanged; import, opens and namespace renamed.` → FLAGGED, exit 1, `canonical_checker_reads_line: true`, every prose token listed as a missing module (of, LandingV1)., Proofs, unchanged;, import,, opens, and, namespace, renamed.). This mirrors the canonical checker exactly (check_native_module_v1.py:46 `if line.startswith('import '):` then `line[7:].split()` — read, not run).
- real_imports.lean (`import IntegratedNativeResultsV45`, `import Fresh.Cascade`, `import Mathlib`, `import IntegratedNativeResultsV44`) → the three real imports of existing modules are NOT flagged; only line 3 `import Mathlib` is hit, with `checker_exempt: true`, matching the checker's explicit Mathlib skip (line 48). Exit 1 due to the Mathlib line only.
- tab_and_bare.lean → `import<TAB>NoSuchModule anywhere` flagged with `canonical_checker_reads_line: false` (the checker's `startswith('import ')` indeed skips tab lines); a bare `import` line matches the lint keyword boundary but yields no tokens and no hit (the checker does not read it either).

Writes: the lint creates no files at all — output is stdout only. Whole-mirror sha256+mtime snapshots before/after the `--all-d` run show zero files created, removed or modified by the lint (the only diffs are the reviewer's own snapshot files).

Corpus run (`--all-d`, mirror D, 402 sources — the corpus grew by two sources during this review; the delivery's saved run covered 401): exactly 5 hit lines, identical to the delivery's saved result:
```
Band2529ExactSplitV1.lean:1                 import Mathlib                                        [checker_exempt]
ClaudeRoot1NextDec3TailV2.lean:8            import of LandingV1). Proofs unchanged; ...           checker_reads
ZCodeTailCanonicalHandoversDec4V2.lean:8    import this V2 file instead of the V1 draft, ...      checker_reads
ZCodeTailCanonicalHandoversDec4V3.lean:7    import and aborted before compiling (...)             checker_reads
ZCodeTailCanonicalHandoversDec4V3.lean:11   import the V2 file instead of the V1 draft, ...       checker_reads
```
Answer: Yes on all three counts — comment lines beginning with the import keyword are flagged (with a faithful `canonical_checker_reads_line` distinction), real imports of existing modules are left alone, and the lint writes nothing anywhere (it has no output directory; stdout only).

QUESTION 5 — Does any script write outside its own directory or modify an input?

Checks performed:
- Static: every write site across the reviewed scripts was read. The evaluator, manifest builder, lint and both fixture runners contain no file-writing code (stdout only); the replay has exactly four exclusive-create writes (`save(...)` with mode `'x'`) plus the table write, all to fixed names inside its own task directory; the consistency runner writes nothing and spawns only the consistency tool, which reads and prints only.
- Dynamic: sha256+mtime snapshot of the whole /tmp mirror taken before any run and after all runs (replay, 8 evaluator CLI probes, lint probes, `--all-d` lint, round-1 fixtures, round-2 fixtures, consistency runner, a second replay attempt). Diff:
  - NEW files outside the reviewer's own tool directories: exactly the replay's four outputs (replay_source_manifests_2026_12_04_v4.json, replay_results_2026_12_04_v4.json, replay_input_hashes_2026_12_04_v4.json, replay_table_2026_12_04_v4.txt), all inside the mirror task directory.
  - REMOVED: none. MODIFIED existing files: none.
- Exclusive create confirmed: a second replay run aborts with `FileExistsError: [Errno 17] File exists: .../replay_source_manifests_2026_12_04_v4.json` — outputs are never overwritten (this is why the brief forbids copying saved result files).
- Runner-internal input hashes: replay reports `read_only_input_hashes_unchanged: true`; consistency runner reports `input_hashes_unchanged: true`.
- Workspace: all 1222 files read by this review were hashed at baseline (18:06:30) and re-hashed after all runs. The only differences are the root session's own concurrent activity during the review (new IntegratedNativeResultsV46 check files, updated ACTIVE_WORKFLOW.json / CURRENT_STATE.json / ZCODE_CURRENT_RUN.json, new ZCODE_ROOT_CHECK_COMMON46_w1.json, a git commit, one new LonelyRunnerFresh source, experiment outputs). Zero changes inside zcode_scratch_codex_tools2_2026_12_04/, zero modifications to any pre-existing file read by this review. The one read-only cross-boundary exception is F2: the consistency tool's hardcoded AUDIT path makes its no-overlay case read the live workspace state files (reads only).

Runner verification (all in the /tmp mirror):
- `run_verdict_fixtures_2026_12_04_v2.py`: matched 19/19, exit 0 — the round-1 fixture suite still matches under evaluator v2, as required.
- `run_round2_tooling_fixtures_2026_12_04_v1.py`: matched 18/18, exit 0, including API/CLI identity on 9 cases, missing def/abbrev/instance prints, common membership/provenance, kind rejection, private handling, census names, and all eight combinations of the consistency exit truth table (exit 0 only at 111).
- `run_consistency_fixtures_2026_12_04_v2.py`: cases A (exit 1, no authoritative run record), B (exit 1, winddown_block_scoped + no_misspelled_winddown_key), C (exit 0, consistent=true, no failed checks) — all three matched, process exit 0. The v1 exit-1 cause claimed by the delivery (fixed-path exclusive create of the result file) is consistent with this reviewer's independent observation of the same mode-`'x'` behaviour in the replay runner.

REVIEW CONTEXT NOTES (not findings)
- The corpus is live: it grew from 260 (round 1) to 262 (delivery replay v4, 17:54) to 263 at this reviewer's 18:07 re-run, with a further source (V46) landing later. Counts in this review are pinned to the stated run times; all shared rows are identical across runs.
- The manifest census deliberately fails closed: unsupported declaration heads, anonymous instances outside the one documented Lean-4.29.1 naming case, and ambiguous defining sources raise rather than guess; the one corpus instance (H1Caps234JoinV2 instDecidableRowBoxBounds) was independently re-derived and matches.
- FINAL means delivered, not accepted (contract rule 10). This review makes no proof-acceptance claim and ran no compiler.
