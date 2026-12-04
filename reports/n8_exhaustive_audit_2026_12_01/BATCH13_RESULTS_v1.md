Rules: 1, 6, 7, 8, 13, 15, 17, 18, 20, 22.

# Batch 13 results

The bounded isolated replay targeted only the existing `Fresh.TailWidthCert` local import closure (688 modules). Ten modules passed; the Fresh closure advanced from 372/688 to 382/688. Stage 11 timed out on `Fresh.Nv_OrderSixPropElevenEN` at 300.223 seconds under the standard 300-second per-module cap; the enclosing stage lasted 302.248 seconds. The runner stopped at the first nonchecked record; no retry was made.

Reconciliation against the frozen 23,249-file baseline records 400 Fresh and 14 Original clean replays (414 cumulative), 22,834 queued, and the one timeout above. The checker closure has 306 modules remaining. There are 1,814 printed Fresh axiom footprints and no unexpected printed axioms. Pinned compiler/package artifacts remain an external trust boundary.

Versioned evidence: `batch13_initial_replay_snapshot_v1.json`, `batch13_replay_progress_v1.json`, `fresh_isolated_replay_v3.json`, `batch13_fresh_axiom_footprints_v1.json`, `batch13_verification_v1.json`, and `reconcile_audit_batch_v7.py`. No source, proof, generator, or `CURRENT_STATE.json` changes were made.

This is a scoped mechanical replay result, not mathematical verification or completion of the broader audit.
