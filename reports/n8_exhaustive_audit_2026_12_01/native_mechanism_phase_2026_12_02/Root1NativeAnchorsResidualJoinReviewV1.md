# Root1 native-anchor residual join: independent review

Rules: 1, 7, 8, 13, 16, 18, 22.

- Reviewed `Root1NativeAnchorsResidualJoinDec4V1.lean`, SHA-256 `53ba8e21a211ae62dfa9603348ea388ac744f0bbb8440ecda6f629661e5f4664`.
- Its acceptance record is exit 0, source hash matches, and both theorem footprints contain only `propext`, `Classical.choice`, and `Quot.sound`.
- `saved_six_cells_cascade_fixes` composes the already checked `Root1SavedCell → Root1Domain` implication with the accepted `Root1NativeAnchorsDec4V5.root1_closed_domain_cascade_fixes`. The inherited `[PROVISIONAL: covering]` label is appropriate for this exact saved-cell domain join.
- `closed_parent_domain_cascade_fixes` takes `Root1Domain` directly. It does not infer closed parent faces from the six open cells. No whole-cell, physical-membership, or broader population claim is made.

The join is mathematically sound at its stated scope. It records the six saved open sorted cells as a consumer of the closed normalized Root1 result; it is separate from the direct theorem on the inclusive parent box.
