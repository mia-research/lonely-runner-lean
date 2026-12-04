# Independent review of scoped native-mechanism work — v1

Rules: 1, 6, 7, 8, 10, 11, 13, 15, 16, 18, 20, 22. Read-only review of `h1_handover_mechanism_v2.md`, `h1_physical_grid_bridge_v2.md`, `band2529_parent_cascade_v2.md`, and `H1HullClearanceV4.lean` plus its recorded isolated check. No Lean run, source edit, sweep, generator, or audit-state write was made by this review.

## Findings

- [P] The corrected h1 physical bridge uses the exact complete residue set `(0,1,3,4,5,6,7,34)` and a positive, strictly ordered endpoint for a least-speed subject; its full-segment interpolation ranges and `Fresh.gridGlobalIsolation` reference are now correct. The endpoint transfer to another subject placement is expressly separate from the displayed physical path.
- [P] The h1v2 max-opening branch comparisons, strict blockers, and closed-clear ties are consistent with the stated hull and native law. The prose should explicitly account for `g0=1` in the reader lists; in particular at E, `E∈[12/5,192/79]⊂[1,7]`, so `g0E` is clear. Every listed stop R lies in `[1,7]`, which gives the same clearance for `g0` throughout. No counterexample was found.
- [P] The saved parent’s exact phase partition has no reachable `x3` blocker at A or H: E→A gives `x4>7x5/9≥49/9`, hence `9x3/x4<324/49<7`; F→H gives `x4>7x6/33≥175/33`, hence `9x3/x4<1188/175<7`. At E, if x4 and x6 both block, `3x6≥75>66≥11x4`, so A strictly exceeds `33/x6` and the alleged tied face is impossible.
- [P] Add the omitted x5 phase bound at F: on the F branch `q6=9x6/x5∈(31,33)`, so `x5F=33x5/x6=297/q6∈(9,297/31)⊂(9,15)`; thus x5 is clear. Equivalently, `x5F>9` from `q6<33` and `x5F≤264/25<15` from the parent box. This repairs an exposition gap, not a branch failure.
- [L] `H1HullClearanceV4.lean` proves two side-conditional endpoint clearances and their combined clear-point theorem. Recorded check exit is 0; all three printed axiom rows are exactly `[propext, Classical.choice, Quot.sound]`. The report-only result is a clear-point statement over the exact hull; it is not a physical-prefix, actual-first-landing, consumer-join, or universal n=8 theorem.
- [NOT ACCEPTED] V1–V3 clearance drafts remain preserved with failed checks and `sorryAx` footprints; they are not compiler acceptance. V4 is the accepted checked artifact.

## Reviewed synthesis wording

Approved with scope stated as follows: “One previously omitted parent now has a complete exact cascade explanation; this does not repair all 25–29 geometry or prove the whole band. The h1 family has a scoped complete-grid physical path for a least-speed subject at any positive scale, plus checked formal endpoint-clearance statements; neither establishes universal n=8 closure. Remaining integration includes formalizing the parent tree and connecting these scoped results to their actual consumers.”

The h1 arithmetic/path reports are report-level derivations; only the endpoint-clearance propositions have the recorded Lean check. The fixed-parent report does not repair the stored union or prove a population-wide result.
