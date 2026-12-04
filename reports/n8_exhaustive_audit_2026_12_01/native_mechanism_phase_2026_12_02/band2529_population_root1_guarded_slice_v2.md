# Fixed parent 1 guarded residual slice, v2

Rules: 1, 7, 8, 9, 13, 15, 18, 22.

**[L, partial-domain application]** `Root1EndpointSlowTransferV4.root1_residual_slice_cascade_fixes` proves `CascadeFixes` for every vector in the exact rational open subbox recorded in `root1_guarded_slice_match_v1.json`. The subbox lies strictly inside parent ID 1's existing sorted residual cell at zero-based ordinal 2, and its strict-order and guard inequalities have positive exact rational margins.

The mechanism reuses the checked fast-core tree on reference readings `(1,2,2,3,g4,g5,g6)`. Its actual fixed endpoint is one of `1`, `9/g5`, `33/g6`, `9/g4`, `41/g6`. The new slow readers are clear at whichever endpoint the reference tree selects because this subbox satisfies `9*g3≤7*g4` and `41*g3≤7*g6`; unchanged pinned/fast readings inherit the reference endpoint clearance. The conclusion uses the existing `exists_fixed_of_lonely` bridge **[PROVISIONAL: counting tool]**. It proves the actual cascade reaches a fixed point, but does not claim the new reading vector follows the reference's intermediate setter word or first landing.

Root checked V4 successfully (exit 0); all nine printed theorem footprints use only the standard three axioms. The independent reviewer confirmed the guard/window and residual-cell scope. The earlier conditional V1 JSON/report are preserved as the derivation history; this v2 record supersedes their compile-status wording only.

This matches only the guarded open slice of one cell. The remainder of parent 1, its other residual cells, and other roots remain **NOT UNDERSTOOD**. It is not a whole-parent or population result, and no isolation failure or proof-gap count is claimed.
