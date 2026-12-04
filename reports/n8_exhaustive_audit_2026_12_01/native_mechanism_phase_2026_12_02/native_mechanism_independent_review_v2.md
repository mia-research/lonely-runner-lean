# Independent review of scoped native-mechanism work — v2

Rules: 1, 6, 7, 8, 10, 11, 13, 15, 16, 18, 20, 22. This version records the exact A-path ranges and B-reader bound in addition to the findings in v1. Read-only review; no Lean invocation, source edit, sweep, generator, or audit-state write.

## Findings

- [P] The h1 physical path is correctly scoped to a least-speed subject with arbitrary `b,d>0`. Its full moving-coordinate ranges are step 1 `[3,201/64]` between `g0=1` and frozen `g2=4`; step 2 `[237/64,4]` between `g1≤201/64` and frozen `g3=5`; step 3 `[67/16,5]` between `g2≤15/4` and frozen `g4=6`; step 4 `[167/32,6]` between `g3≤17/4` and frozen `g5=7`. The grid indices `(0,1,3,4,5,6,7,34)` are complete modulo 8. The correct source theorem name is `Fresh.gridGlobalIsolation` (namespace `Fresh`, not `Fresh.Grid`). The report separately limits endpoint transfer for interior subjects to identical normalized positive absolute-disparity sets; it does not claim the displayed path for other placements.
- [P] The h1v2 native max-opening branches, strict blockers, and closed-clear ties are consistent with the saved hull; no mathematical counterexample was found. Explicitly name the omitted `g0=1` reader at E: `E∈[12/5,192/79]⊂[1,7]`, so it is clear. The other stop branches likewise put `g0R=R` in `[1,7]`.
- [P] The saved `[25,29)` parent has no reachable `x3` blocker at A or H: E→A gives `x4>7x5/9≥49/9`, hence `9x3/x4<324/49<7`; F→H gives `x4>7x6/33≥175/33`, hence `9x3/x4<1188/175<7`. At E, simultaneous x4/x6 blocking cannot tie: `3x6≥75>66≥11x4`, so `A=9/x4>33/x6`.
- [P] Supply the missing x5 phase at F: selected top blocking means `q6=9x6/x5∈(31,33)`, hence `x5F=33x5/x6=297/q6>9`; the parent box also gives `x5F≤264/25<15`. Therefore x5 is clear in `[9,15]`. This fills an exposition gap only.
- [L] `H1HullClearanceV4.lean` checks two closed-side endpoint clearance statements and their combined clear-point theorem. Recorded isolated check exit 0; the three axiom rows are exactly `[propext, Classical.choice, Quot.sound]`. It is a clear-point theorem over the exact hull, not a physical-prefix, first-landing, consumer-join, or universal theorem. V1–V3 failed attempts and their `sorryAx` logs remain preserved, not accepted.

## Final synthesis approval

Approved with these scope limits: one previously omitted parent now has a complete exact cascade explanation; this neither repairs all 25–29 geometry nor proves the whole band. The h1 family has a scoped, report-level complete-grid physical path for a least-speed subject and checked formal endpoint-clearance statements; neither establishes universal n=8 closure. Remaining integration includes formalizing the parent tree and connecting the scoped results to their actual consumers.

The parent cascade partition and h1 path are exact report-level derivations, not new checked theorems. Only the endpoint-clearance propositions have the recorded Lean check. No population-wide or global proof claim follows.
