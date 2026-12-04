# Root1 low-g4 rolling review

Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

## Reviewed source and acceptance

I reviewed `Root1LowG4RollingDec3V3.lean` at SHA256
`bf3274aa20f64a33d5cf20ab48fccb4a45721e41f079167989dab43cd6c772a5` against
`Root1LowG4RollingDec3V3.check_v1.json`. The check records exit code 0 and four
new theorem footprints, each with only `propext`, `Classical.choice`, and
`Quot.sound`. The recorded source hash matches the current V3 source.

## Mathematical review and scope

The result applies to the two exact strict-open saved cells `Root1Cell1` and
`Root1Cell4`. Each supplies `g4 < 41/8`, while the shared parent box supplies
`g5 > 7` and `g6 > 25`. In the actual `AReached` disjunction:

- The direct E branch requires `7*g5 < 9*g4`, contradicted by
  `7*g5 > 49 > 369/8 > 9*g4`.
- The F branch requires `7*g6 < 33*g4`, contradicted by
  `7*g6 > 175 > 1353/8 > 33*g4`.

Thus `AReached` is false, and `ReachesX` is false because it includes
`AReached`. The accepted `root1_cascade_fixes` theorem requires its `XClear`
condition only under `ReachesX`, so the implication is discharged
contradictorily on each of the two cells. This gives `CascadeFixes` from the
initial time on each entire open cell.

This review approves only those two saved open cells and their actual
conditional-consumer application. It does not cover their excluded boundary
faces, the other four cells, or all of parent 1. `[PROVISIONAL: covering]`
remains attached to the saved-cell/domain join under the governing rules.
