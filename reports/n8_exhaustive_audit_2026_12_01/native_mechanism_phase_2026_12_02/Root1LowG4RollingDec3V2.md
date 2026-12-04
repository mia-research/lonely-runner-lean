Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 low-g4 cells — V2 pending root check

[PROVISIONAL: covering] This report-only proof draft applies the accepted Root1 mechanism to exactly two already saved open records, ordinals 1 and 4 of parent id 1. It does not add new arrangements or extend across excluded faces.

Both exact cell predicates include `g4<41/8`, while their common open parent box gives `7<g5` and `25<g6`. The source-defined `AReached` alternatives are:

- E direct: `7g5<9g4`. But `7g5>49` and `9g4<369/8<49`, contradiction.
- F: among its conjuncts, `7g6<33g4`. But `7g6>175` and `33g4<1353/8<175`, contradiction.

Thus `¬AReached`, hence `¬ReachesX`, on each entire exact open cell. The accepted `root1_cascade_fixes` theorem requires `XClear` only when `ReachesX`; this premise is therefore discharged vacuously, giving actual CascadeFixes on each cell.

V1 is preserved and uncredited after a binder-order precompile finding; V2 derives `Root1Domain` before destructing its bound proof. The Lean draft `Root1LowG4RollingDec3V2.lean` is awaiting root's serial compile. It has `#print axioms` for every new theorem. The two cell-to-domain inclusions use the accepted strict-open-cell domain join. No claim concerns the other four cells or the excluded tick faces.

V2 Lean source SHA256: `9a03e0a507cb864c8a2e91f5c9c2a021b7fd130ee0e942c6161768756aeb468e`.
