Rules: 1, 6, 7, 8, 13, 15, 17, 18, 20, 22.

# Batch 12 results

The bounded isolated replay targeted only the existing `Fresh.TailWidthCert` local import closure (688 modules). Five modules passed; the Fresh closure advanced from 366/688 to 371/688. Stage 6 timed out on `Fresh.Nv_OrderSixPropElevenN` with Lean subprocess runtime 300.328 seconds under the 300-second per-module timeout; the enclosing replay stage lasted 302.763 seconds. The runner stopped at the first nonchecked record; no retry was made.

Ledger reconciliation against the frozen 23,249-file baseline now records 389 Fresh and 14 Original clean modules (403 cumulative), 22,845 queued, and the one timeout above. The checker closure has 317 modules remaining. There are 1,777 printed Fresh axiom footprints and no unexpected printed axioms. The pinned Lean 4.29.1 toolchain and external package artifacts remain a trust boundary.

Versioned evidence: `batch12_initial_replay_snapshot_v1.json`, `batch12_replay_progress_v1.json`, `fresh_isolated_replay_v3.json`, `batch12_fresh_axiom_footprints_v1.json`, `batch12_verification_v1.json`, and `reconcile_audit_batch_v6.py`. No retry, proof-source edit, generator run, or `CURRENT_STATE.json` update was made. The Band2529Tranche source/job remains outside the frozen baseline and untouched.

This is a scoped mechanical replay result, not mathematical verification or completion of the broader audit.
