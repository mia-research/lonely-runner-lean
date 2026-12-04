# Fixed parent 1: guarded slow-reader transfer, v1

Rules: 1, 7, 8, 9, 13, 15, 18, 22.

## Mechanism and exact domain

The saved parent ID 1 has tuple `(2,2,4,5,7,25)` and six strictly sorted residual cells. The exact domain below is a proper continuous slice of that parent, not a claim about all of it:

`g0=1`,
`2≤g1≤3`, `2≤g2≤3`, `4≤g3≤5`,
`5≤g4≤6`, `7≤g5≤8`, `25≤g6≤26`,
`g1≤g2≤g3≤g4≤g5≤g6`,
with guards `9*g3≤7*g4` and `41*g3≤7*g6`.

Use the reference vector `(1,2,2,3,g4,g5,g6)`. It satisfies the already paid parent-0 hypotheses and has the same pinned and fast readings. The existing fast-core tree gives a fixed endpoint with label among `R=1`, `9/g5`, `33/g6`, `9/g4`, `41/g6`. The V3 draft extracts this finite endpoint label by reusing the accepted E/F/A/H/G step/fixed lemmas and their exact branch conditions.

For any slow reading `d∈[1,g3]`, the endpoint product is at least 1 and at most 7:

| Endpoint | Exact upper bound for `d*R` |
|---|---|
| `R=1` | `d≤g3≤5<7` |
| `R=9/g5` | `9d/g5≤45/7<7`, since `g5≥7` |
| `R=33/g6` | `33d/g6≤33g3/g6<7`, from `41g3≤7g6` |
| `R=9/g4` | `9d/g4≤7`, from `9g3≤7g4` |
| `R=41/g6` | `41d/g6≤7`, from `41g3≤7g6` |

The endpoint lemmas also give `R≥1`. Therefore `d*(R/8)∈[1/8,7/8]`, the closed lap-zero clear interval. The old fast readings are unchanged and clear at the reference endpoint; `g0=1` is unchanged. The V3 target concludes `CascadeFixes` for the new readings using the existing bounded-clear-point bridge **[PROVISIONAL: counting tool]**. This identifies the same fast-core endpoint mechanism with two new slow-reader faces. It does not claim that the new reading set follows the reference's intermediate setter word or has the same first landing.

## Exact existing residual match

Parent 1's residual record at zero-based ordinal 2 is:

`[1,0,4,0,2,0,0,4,16,16,16,16,16]`.

Under the saved sixteenth-offset schema this is the open cell `(2,9/4)×(9/4,3)×(4,5)×(41/8,6)×(7,8)×(25,26)`, restricted to strict order.

The rational open subbox

`(41/20,43/20)×(23/10,12/5)×(81/20,41/10)×(53/10,27/5)×(149/20,151/20)×(507/20,509/20)`

lies strictly inside that cell, satisfies strict coordinate order, and satisfies both guards uniformly. The exact margins are:

- `max(9g3)=369/10 < min(7g4)=371/10`, margin `1/5`;
- `max(41g3)=1681/10 < min(7g6)=3549/20`, margin `187/20`.

All six intervals have positive width, so this is a nonempty continuous open region of the existing admissible residual, not a sampled arrangement. The Lean draft packages the interval bounds as `Root1ResidualSlice` and derives the guarded domain before applying the cascade theorem.

## Limits and status

This is a partial root-1 match only. The rest of parent 1, its other five strictly sorted residual cells, and other roots remain **NOT UNDERSTOOD** unless separately matched. No isolation failure or population proof-gap count is inferred. The source/cell join does not recover recursive split ancestry from merged leaves.

`Root1EndpointSlowTransferV3.lean` and `root1_guarded_slice_match_v1.json` are report-only artifacts. At the time this note was staged, the root-owned serial compiler check of V3 was pending; no Lean acceptance is claimed here. The JSON records the exact residual row, rational interval endpoints, guard extrema and input hashes.

No new arrangement vector, cascade execution, sweep, population, certificate, or generator change was made.
