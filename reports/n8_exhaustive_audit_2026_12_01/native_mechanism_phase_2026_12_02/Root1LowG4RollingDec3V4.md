Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 low-g4 cells — V4 accepted scope

[PROVISIONAL: covering] The accepted V3 formalization proves actual `CascadeFixes` on exactly the two existing strict-open saved cells `Root1Cell1` and `Root1Cell4`. Each has `g4<41/8`, `g5>7`, and `g6>25`. These bounds make both actual `AReached` alternatives impossible:

- E direct would require `7g5<9g4`, while `7g5>49>369/8>9g4`.
- F requires `7g6<33g4`, while `7g6>175>1353/8>33g4`.

Therefore `ReachesX` is false. The accepted `root1_cascade_fixes` consumer needs `XClear` only when `ReachesX`, so its conditional premise is discharged vacuously. No other cell, excluded boundary face, or parent-wide extension is claimed.

Independent review approved this exact scope. The V3 standalone check and common import both exited 0; four theorem footprints are standard axioms only, and the integration record includes the two cell cascade theorems.

## Provenance

- V3 source: `bf3274aa20f64a33d5cf20ab48fccb4a45721e41f079167989dab43cd6c772a5`
- V3 check record: `1264d64bbeeb4bf5e759e8edecf00b8e16eb30fb3e1c3c98b0ce6eb08ecd9ead`
- V3 check log: `2265d4ed6d30b15447936ae7e4a8c6af65e633e4520342fe312f093efbec9e8a`
- Independent review: `Root1LowG4RollingReviewV1.md`, SHA256 `fe2d4253a800a6fddf05f9672e5cc02650d69dae8ea25d49a928564a13ac646c`
- Common import check: `IntegratedNativeResultsV10.check_v1.json`, SHA256 `ebdea6d2ebf40a611d34c665610c287f667b00ba4a95e3c5f48ddfe124bf4a94`

V1 and V2 failed drafts remain preserved and uncredited. This V4 note does not modify them or the accepted V3 source.
