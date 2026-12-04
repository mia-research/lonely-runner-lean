# Audit checkpoint and next batches

Rules: 8, 13, 15, 17, 18, 20, 22. 1 December 2026. Controlling scope: AUDIT_CONTROL.md. The owner explicitly authorised subagents to prevent compaction drift. This is an audit, with the earlier weekly proof plans still suspended.

## Completed checks

- Current Lean source census: 23,249 files across Fresh (21,755), original (1,438), nested Fresh (56); 3,175,891,895 bytes. Every file hashed and lexically indexed. The 6,449,055 declaration matches are lexical, not elaborated Lean declaration counts.
- No files changed during individual census reads; no added/removed source paths during scan. This is not an atomic repository snapshot. See source_hash_recheck.json for subsequent rehash.
- docs/n8 and experiments/n8: 24,171 files, 7,041,889,882 bytes content-hashed, no read/set drift. Hashing is not mathematical review. Includes 224 experimental Lean files queued for role and duplicate classification.
- Fresh size distribution: largest file11.4MB, approximately0.4%; top100 total13.9%. Scope is Fresh only.
- Local refs: root83 refs/10 distinct trees; nested16 refs/11 distinct trees. Tree identities inventoried; historical source contents not all audited.
- Static local import graphs: no cycle candidates; Fresh has25 missing source imports (cap51 Slice01–19 and21–26), original/nested Fresh have none. This is not compiler-resolution proof. Missing source is a reproducibility issue, not a mathematical counterexample or authority to regenerate existing work.
- Lexical flags: five native_decide uses in three Fresh modules; two sorry uses in original Theorem121_Main and Theorem52_Weyl. No Fresh sorry candidate in this scan. Flag_import_reachability.json separates module reachability from theorem-level axioms. The two original holes are outside inspected APGridView/ArrangementShapeN closures.
- Isolated replay pilot: Framework, Nv_Defs and TailStrip49Compute checked with Lean4.29.1, using only isolated local Fresh outputs and pinned external dependencies. Total compiler time about8.1 seconds. These three small root modules do not provide a representative estimate for giant generated proofs.
- Semantic findings are scoped and rules-reviewed. Two wrapper-signature defects have exact source-level contradiction derivations; valid underlying sector mathematics is credited. Sorting is already paid. Current kernel route has missing source dependencies; written theorem and present replayability remain distinct.
- Certificate findings are saved in certificate_findings.md. Complete namespace census for three bounded families accounts for30,088 subject instances exactly once; this is not fresh replay. A bounded exact diagnostic found a genuine omission in the stored [25,29) resister/main piece union and supplies its forced two-move cascade landing. It does not test every other certificate type or count all affected roots. The conditional Lean piece theorems remain sound within their supplied membership premises.
- Subsequent rehash of all23,249 proof-source files found no changes from census hashes. cap51 has2,999 certificate chunk sources,25 JSON manifests, but only Slice20.lean among the26 aggregate slice imports; missing aggregation is distinct from missing all underlying data.

## Explicit queue and dependency order

1. Reconcile the certificate auditor's family report and exact coverage diagnostic with current consumers and prior repairs. Preserve every exact witness and distinguish a missing membership certificate from failed isolation. Do not rerun exploratory searches.
2. Resolve the25 missing imports from current generation status and historical objects before regeneration. Check existing manifest, Git paths and any renamed slices; preserve baseline hashes and provenance.
3. Classify experimental Lean copies and historical trees by role and content identity; identify extra live assembly roots from the declaration index. Historical recovery must precede declaring work lost.
4. Cost clean replay with representative generated small/large certificates and consumers, then run checkpointed dependency-ordered batches. replay_isolated.py has no existing-Fresh fallback, checks source hashes, records compiler logs, dependency-output hashes, timeouts and failures. Extend carefully for original/nested contexts. Current replay workitems:3 checked,23,246 queued. No claim all imported dependencies have been rebuilt.
5. Export and inspect declaration-level axiom dependencies for actual assembly theorems and generated-family consumers. Ordinary theorem premises need separate semantic review; axiom printing cannot expose false supplied hypotheses.
6. Reconcile every certificate family with its exact domain, checker soundness, enumeration/geometry coverage and load-bearing consumer. Standalone valid instances do not imply their union exhausts a parent domain. Applicable existing covering claims retain [PROVISIONAL: covering].
7. Produce the proof-status synthesis only after the ledger has explicit dispositions. Semantic_disposition workitems remain queued until evidence is attached, even where a scoped report already provides useful findings.

Generated modules should receive semantic dispositions through their actual checker/family/consumer relationships, with per-file hashes and replay evidence. File count is not a count of independent mathematical arguments. This does not waive checking every certificate or the universal domain/coverage argument.

## Resumption discipline

Do not resume from a remembered narrative alone. Read AUDIT_CONTROL.md, this checkpoint, rules_review.md, semantic_findings.md, certificate_findings.md when present, inventory_summary.json and isolated_replay.json. audit.sqlite workitems is the per-source queue. Root owns its writers. Never reinterpret queued as checked or existing olean as source replay. Other-session changes must be recorded as drift. No proof source, branch or commit is changed by this audit.
