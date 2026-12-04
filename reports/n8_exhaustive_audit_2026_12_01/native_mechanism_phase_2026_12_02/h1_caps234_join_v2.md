# Fixed 234 caps-row Hull join — V2 draft

Rules: 1, 6, 13, 15, 18, 20, 22.

This version preserves V1 and addresses the isolated-checker diagnostics: finite list evaluation has `maxRecDepth 4096`, and `RowBoxBounds` has an explicit decidability instance so the rowwise `by decide` theorem has a `DecidablePred`.

## Exact source and finite transcription

The literal table in `H1Caps234JoinV2.lean` consists of exactly the ordered 234 rows in `batch6_caps_reconciliation_v1.json`, pinned by source SHA-256 `8a7c037b7fa104925d6cee1f0c10ae3b7d81f7ca874104e4924749ca5fa1d7ad`. Every row has `D=64`, six integer coordinates, and its saved rational lo/hi equal `n_i/64` and `(n_i+1)/64`. The read-only V2 verifier checks literal-to-source ordered identity and these rational endpoints. Its exact result is `h1_caps234_literal_provenance_v2.json`.

The whole row boxes are within the accepted hull by the integer comparisons

- `198 ≤ n0` and `n0+1 ≤ 201`;
- `237 ≤ n1` and `n1+1 ≤ 240`;
- `268 ≤ n2` and `n2+1 ≤ 272`;
- `334 ≤ n3` and `n3+1 ≤ 336`;
- `448 ≤ n4` and `n4+1 ≤ 450`;
- `2339 ≤ n5` and `n5+1 ≤ 2350`.

These bounds match the rational hull endpoints after scaling by 64, including the closed boundaries. The Lean finite facts are stated using `by decide`; the downstream theorem proves any tuple in any listed box satisfies `H1Hull.Hull`.

## Physical conclusion and caller obligation

The composed theorem applies the accepted `H1PhysicalAdapterV2` only when the caller supplies an actual `IsArrangement`, `IsDmin`, a tuple in one of the listed closed boxes, and the explicit equality between the normalized physical disparity image and `Finset.image g Finset.univ`. Under these premises it yields a clear parameter `R∈[1,7]`, physical `IsolatedAt` at `R/(8*m)`, `Isolation`, and native `CascadeFixes` from `1/(8*m)`.

This is not a proof that the stored 234 rows are physical arrangements, that every recorded point has the required image equality, or that a global 234-domain join is checked. It adds no new population or sweep.

## Status distinctions

- **[S] Source:** exact fixed ledger, hash, IDs, D, n, and lo/hi.
- **[D] Diagnostic:** V2 read-only provenance script confirms all 234 literal rows and exact integer box bounds.
- **[L pending] Lean:** V2 source awaits the parent-owned isolated compile. V1 failed only on max recursion depth and missing `Decidable` synthesis for `RowBoxBounds`; this version addresses those diagnostics. No worker compiler invocation has occurred.
- **[A] Caller premise:** normalized image equality and physical arrangement hypotheses remain explicit.
