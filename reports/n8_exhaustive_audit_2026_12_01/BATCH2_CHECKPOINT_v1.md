# Audit batch 2 — running checkpoint

Rules: 8, 13, 15, 17, 18, 20, 22. User authorised the next batch after BATCH1_RESULTS_v1.md. Scope remains exhaustive audit; no proof repair, generation, exploratory search or active-process mutation.

Root replay exec session57925 is running six explicitly recorded targets in batch2_replay_targets_v1.json. Use fresh_isolated_replay_v3.json for live statuses, not the legacy v1 manifest. Driver v3 reuses only prior isolated build outputs whose source, output and dependency hashes match; it checks compiler identity, package pins and package HEADs against the existing trust manifest. It preserves old attempt logs and returns nonzero for incomplete closure; negative empty-replay check saved. Four small grid certificates precede a single300-second retry of previous CertRR.B09836 timeout, then a new larger CertRS.B04438 target. Do not relaunch a second writer/compiler.

After this compiler batch ends, root must generate and execute declaration-level export from the successful isolated modules: template batch2_declaration_export_template_v1.txt. Adapt pretty-printer lift to `liftTermElabM do PrettyPrinter.ppExpr info.type`, and include LandingRule.landing_rule/landing_isLeast among selected types. Record all local declaration direct constants and selected theorem types/axioms; compute actual dependency closures separately from source-import reachability. Root is sole compiler. Preserve any helper error and correct only new audit helper files, never proof sources.

Agents:
- semantic_audit: batch2_landing_semantics_v1.md pending; exact caller premises, internal proved inputs, local-neighbourhood first-isolation statements, generic singleton packaging distinction, actual consumers. Existing LandingGeneral/Arrangement/Path already generalise the local law and must be credited.
- certificate_audit: batch2_strip_tailwidth_linkage_v1.md pending; generator/decoder/checker/manifests/root-slice/consumer linkage and exact domains, no replay or regeneration.
- rules_auditor approved briefs in rules_review_batch2_briefs_v1.md; reviews scoped findings/final claims.

An initial agent count comparison incorrectly treated cap51's394 cut-subtree files as new drift; root corrected it before any user-facing drift claim. Prior baseline already has3393 certificate input sources plusSlice20,3394 total. Actual set/hash comparison is required; do not retain that mistaken inference.

Current costs vary substantially on this shared machine; a read-only snapshot showed24GiB RAM and about6.6GiB swap in use while other proof jobs ran. This is resource context, not a proven causal explanation or permission to alter their processes. No full-corpus time estimate follows from these few timings.

On resume read rules, CURRENT_STATE.json, this file, v3 manifest, agent reports, then poll running session. Final batch2 results must update SQLite with actual checked/timeout/queued states and preserve batch1 attempt evidence.
