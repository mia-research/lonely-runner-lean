Rules: 1, 7, 8, 9, 13, 15, 16, 18, 22.

# Next pair review — accepted scoped results

## A. Fresh-f-at-C, c-return tail subcase

`TailFreshSlowReturnContinuationV7` and `TailFreshSlowReturnResolutionV12` are Lean-checked with only `propext`, `Classical.choice`, and `Quot.sound` in their printed footprints. V7 assumes the pinned/order/noBand frame, the actual initial `b→c→b→f` moves, the explicit c-return condition `hret : InWay c E`, the late-phase interval, and `3c<b`; it then gives `8f<3c`, the endpoint bounds `D<227/1064`, `E<1/3`, and an actual next maximum at E excluding f and the anchor 1. The late-phase and c-return premises remain explicit; without c-return, the `8f<3c` conclusion is not established.

V12 resolves the old-selector cases at E: if b is selected, c clears by the accepted return exclusion and f by its exact opening; noBand forces an outsider at F. If c is selected, f clears at F; when b is clear there an outsider is forced at F, and when b remains active the actual selector either is already outside `{b,c,f,1}` or selects b, after which c, f, b, and 1 clear at G and noBand forces an outsider. Thus this returned-c subcase forces intervention or resolves the b/c selector branch. It does not close the full fresh-origin branch or the whole comparable tail.

## B. Fixed parent 1 guarded slice

`Root1EndpointSlowTransferV4` is Lean-checked with nine printed theorem footprints, each using only the standard three axioms. For every vector in its `Root1ResidualSlice`, the saved reference endpoint tree transfers clearance to the slow readings under `9*g3≤7*g4` and `41*g3≤7*g6`, then obtains `CascadeFixes` through the existing `exists_fixed_of_lonely` bridge **[PROVISIONAL: counting tool]**.

The **[PROVISIONAL: covering]** exact cell-join verification matches the strict rational open subbox to parent 1, residual-cell ordinal 2, with guard margins `1/5` and `187/20`; this is a nonempty slice of one omitted cell, not coverage of that cell or parent. The earlier v1/v2 provenance files remain preserved. V3 records and the verifier checks the one corrected source-hash transcription against both the current file and its accepted check record; no proof source or mathematical data changed.

## Verification and limits

`NEXT_PAIR_VERIFICATION_v1.json` records source/output/import hashes, all accepted axiom rows, the independent cell match, and unchanged canonical audit state. Failed or superseded attempts remain preserved and receive no theorem credit. These results do not establish whole-band/global coverage, close other residual families, or remove the provisional bridge tag.
