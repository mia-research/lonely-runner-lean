# Audit execution batch 1 — in progress, 1 December 2026

Rules: 8, 13, 15, 17, 18, 20, 22. User said “Let start the plan then.” AUDIT_CONTROL.md and CHECKPOINT.md remain controlling; earlier weekly proof plans remain suspended. Read the full rules file on resume. No active proof edits, regeneration or commits are authorised by this audit batch.

## Work assignments

- /root/semantic_audit: resolve cap51 source aggregation against actual generators, manifests, live processes and Git history. Report cap51_source_reconciliation_v1.md pending.
- /root/certificate_audit: reconcile the single exact [25,29) omitted point with current emitted Lean lists, consumers, bulk schema and other existing certificate definitions. Report window2529_reconciliation_v1.md pending.
- /root/rules_auditor: assignments approved in rules_review_batch1.md; progress and final claims reviewed on request.
- Root owns all SQLite writes, source/dependency provenance, clean replay and historical identity census.

## Root progress and running process

Fresh representative replay is running in exec session75960. Poll rather than relaunch. It uses replay_isolated.py and isolated_replay.json, isolated_build/ and isolated_logs/. Targets: three Cert modules, three CertRR, three CertRS, a small cap17 chunk, a large cap51 chunk and a Strip49 chunk, with complete local prerequisite closure. Limit30 modules, timeout120seconds each. Checked prerequisite modules and initial generated certificates already recorded; remaining target status must be read from manifest, not inferred here. No existing campaign binary fallback. External compiler/package trust manifest saved as external_trust_boundary_v1.json.

replay_isolated_v2.py is prepared and syntax-checked for per-surface replay. After this Fresh batch ends, the intended next clean target pair is original APGridView and ArrangementShapeN, whose combined local closure has14 modules. Run one audit compiler at a time. Use --surface original --limit20 --timeout120. This is not a full-corpus rebuild.

Historical identity census completed:21 distinct local-ref trees,11,718 distinct tracked Lean blobs,558 blobs not identical to current census sources. Evidence historical_source_summary_v1.json / historical_proof_sources_v1.jsonl / historical_only_blobs_v1.json. Identity/recovery inventory only; historical mathematical relevance is still queued. Current source hashes matched baseline during this pass.

Of224 experimental Lean files,35 exactly match current proof source SHA256s;189 require role review. experimental_source_roles_v1.json records full paths/identity. SQLite workitems updated for35 checked duplicate classifications and558 queued historical-relevance items. Other source semantic/replay work remains explicitly queued.

## Scoped findings arriving from agents, pending root reconciliation

cap51: extraction and compilation processes are live and untouched. Older pipeline waits for unpadded manifest_cap51_2.json while producer writes padded manifest_cap51_02.json; resume_v4 uses PID waiting instead. This mismatch is not assumed to explain all missing aggregate files. Existing25 manifests reference3393 certificate sources (2999 ordinary chunks plus394 cut-subtree sources), all present, zero declared failures, contiguous exact root index coverage. OnlySlice20 aggregate currently exists. Distinguish unfinished live aggregation from lost mathematics and from fresh Lean replay.

[25,29): the exact point is absent from both current emitted Lean piece lists as well as stored JSON unions. Existing generic fixed/window certificate definitions accept its exact cascade landing with singleton faces; that point-specific membership is not a universal repair or membership in the omitted recorded list. Current bulk schema and consumer details await the agent report and root review.

All findings need exact source/line evidence and hash reconciliation from final agent reports before synthesis. Do not treat this progress checkpoint as proof that either batch has completed.
