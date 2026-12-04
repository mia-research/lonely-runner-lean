Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Root1 saved residual join — v4

[PROVISIONAL: covering] This report joins only the six existing parent-id-1 residual rows to the accepted Root1 family. It does not generate arrangements or make a full-parent or population claim.

## Exact saved cells

V2 corrects V1 ordinal 1 and ordinal 5: row 1 has `hi3=16`, hence `4<g3<5` (V1 accidentally imposed `g3<33/8`); row 5 has `hi5=16`, hence `7<g5<8` (V1 accidentally imposed `g5<57/8`). V1 is preserved and uncredited; V2 matches all source rows exactly.


The fixed parent id 1 is `(2,2,4,5,7,25)`. The six row records have no embedded ordinal; ordinals below are their zero-based order among parent id 1's records in the authoritative gzip file. Each listed coordinate interval is open, and the saved residual region also requires strict order `1<g1<g2<g3<g4<g5<g6`.

| ordinal | g1 | g2 | g3 | g4 | g5 | g6 | BoxXY subbox | old Root1ResidualSlice |
|---:|---|---|---|---|---|---|---|---|
| 0 | (2,9/4) | (2,9/4) | (4,5) | (41/8,6) | (7,8) | (25,26) | disjoint | disjoint |
| 1 | (2,9/4) | (9/4,3) | (4,5) | (5,41/8) | (7,8) | (25,26) | disjoint | disjoint |
| 2 | (2,9/4) | (9/4,3) | (4,5) | (41/8,6) | (7,8) | (25,26) | disjoint | contained |
| 3 | (9/4,11/4) | (9/4,3) | (4,5) | (41/8,6) | (7,8) | (25,26) | contained | disjoint |
| 4 | (11/4,3) | (9/4,3) | (4,5) | (5,41/8) | (7,8) | (25,26) | disjoint | disjoint |
| 5 | (11/4,3) | (9/4,3) | (4,5) | (41/8,6) | (7,8) | (25,26) | disjoint | disjoint |

The exact six source rows, Fractions, predicates and SHA256 inputs are retained in `Root1ResidualJoinDec3V2.json`; `Root1ResidualJoinDec3V2.py` reconstructs them from the fixed roots and gzip records and asserts the reported containments.

## Paid and remaining subdomains

- [PROVISIONAL: covering] Every point in each saved open sorted cell satisfies `Root1Domain`: the open intervals lie inside the corresponding parent bounds and strict ordering implies the required weak comparisons. The Lean join consumes the accepted `root1_cascade_fixes` theorem on each cell under its exact premise `ReachesX g → XClear g`.
- [PROVISIONAL: covering] In each cell, the accepted old guard consumer separately pays the closed subdomain `9*g3≤7*g4 ∧ 41*g3≤7*g6`. The exact `Root1ResidualSlice` open box is strictly inside cell ordinal 2 and satisfies both guards; its open faces stay strict.
- [PROVISIONAL: covering] The accepted `BoxXY` open box lies strictly inside cell ordinal 3 only. Exact interval extrema establish `Root1Domain`, `ReachesX`, and an x5 blocker at X there; the accepted `boxXY_cascade_fixes` theorem supplies the actual word and fixed point. This BoxXY region lies outside the main theorem's `XClear` premise.
- [PROVISIONAL: covering] For each cell `Cᵢ`, the current paid union is `Cᵢ ∩ (OldGuard ∪ (ReachesX → XClear) ∪ BoxXY)`. The exact complement is `Cᵢ ∩ ¬OldGuard ∩ ReachesX ∩ ¬XClear ∩ ¬BoxXY`; it remains **NOT UNDERSTOOD** under Claude report v4. No complement count, arrangement type count, or isolation-failure claim is made.

## Boundary scope and provenance

The residual cells and both matching boxes are open; excluded tick faces and ties are outside these cell-matching claims. `OldGuard` includes equality faces because its comparisons are non-strict. `XClear` treats equality at each strict blocker-window boundary as clear. No claim extends across an outer cell face or to all weakly sorted Root1 points.

Input hashes and stable-read before/after digests are in the JSON artifact. The historical v1/v2 guard-slice metadata is preserved; this join uses the corrected v3 record and does not rewrite or bypass its correction.


## Accepted formal join

Root accepted `Root1ResidualJoinDec3V3.lean` (exit 0; eight printed theorem/helper rows, standard axioms only). Its exact six `Root1Cell` predicates match the six authoritative open records, and every saved cell point implies `Root1Domain`. The old-guard consumer remains conditional on `9*g3≤7*g4 ∧ 41*g3≤7*g6`; the handover consumer remains conditional on `ReachesX → XClear`.

The accepted `Root1ResidualJoinDec3ExtendedV2.lean` adds two conditional consumers for any of the six cells: `ReachesX → ¬XClear → YEntry → YTailOK` and its reduced-tail form `ReachesX → ¬XClear → YEntry → YTailOKR`. Both join the exact saved-cell domain to accepted CascadeFixes theorems (root compiler exit 0; standard axioms only). Their premises remain explicit; no all-cell cascade conclusion is claimed. BoxXY and the old residual slice retain their exact single-cell matches above. The remaining complement is unclassified and remains **NOT UNDERSTOOD**.


The exact set of points satisfying these conditional premises was not proved to cover the six cells. In particular, any point with `ReachesX`, `¬XClear`, `YEntry`, and `¬YTailOKR`, outside the old guard and BoxXY, remains **NOT UNDERSTOOD**. This is not an isolation-failure or global-gap claim.
