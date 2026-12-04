Rules: 1, 7, 8, 9, 13, 15, 16, 18, 22.

# Claude Root1 Dec 3 — orientation checkpoint v1

Report-only. No compiler, cascade, sweep or population run. Nothing below is accepted until root reviews it.

## What was read (exact declarations, not filenames)

- `Root1EndpointSlowTransferV4.lean`: `Root1Domain g` is `g0=1`, `g1,g2∈[2,3]`, `g3∈[4,5]`, `g4∈[5,6]`, `g5∈[7,8]`, `g6∈[25,26]`, `g1≤g2≤g3`. The transfer runs the paid tree on the reference `(1,2,2,3,g4,g5,g6)`, takes its fixed endpoint `R∈{1, 9/g5, 33/g6, 9/g4, 41/g6}` (scaled `R=8t`), and transports slow clearance by `1≤d·R≤7`. The guards `9g3≤7g4`, `41g3≤7g6` are used only at the endpoints `9/g4` (A) and `41/g6` (G); at `1`, `9/g5`, `33/g6` the bounds `g3≤5` suffice. Bridge `exists_fixed_of_lonely` [PROVISIONAL: counting tool]; no first-landing claim.
- `Parent2529CascadeV3/Phases/Start/Moves/AHLandingV2/Terminal/ChainsV1/CompositionV1.lean`: the paid parent `Parent g` has `g3∈[3,4]`. The actual word is S→E (`9/g5`, setter x5) →[F (`33/g6`, setter x6)]→ A (`9/g4`, setter x4) →[G (`41/g6`, setter x6)], every step proved as the native `step`, no bridge. The parent's `h36 : 36≤7g4` is exactly `9·max(g3)≤7g4`: it is the parent's own x3-clear-at-A guard.
- `SlowCore2529ExtensionV3.lean` (slow readings in `[1,4]`) and `Parent2529BoundedClearV2.lean` (endpoint `R∈[1,7/4]`).
- Guarded slice records v1–v3 and match JSON v1/v3 (v3 is a provenance/schema correction only).

## Orientation finding (derivation, to be checked in the successor artifact)

Root1 differs from the paid parent only in `g3∈[4,5]`. On S, E and F the x3 reading `g3·R` stays in `[1,7]` for every Root1 point (`R≤1`, `≤9/7`, `≤33/25` respectively), so those phases are the parent's phases verbatim. The guards fail exactly when x3's reading at A or G lies in `(7,9)`, i.e. x3 is within `1/8` of its first lap. The native rule then makes x3 a setter: its next opening is `R=9/g3` (lap 1), the same first-lap exit law that sets E (x5) and A (x4). At A it dominates the other possible blocker x6 (`41g3<9g6`, since `205<225`).

Next: a report-only Lean draft proving the actual handovers A→X and G→X (X = `9/g3`) on `Root1Domain`, the exact X-phase clear conditions, and a full-word `CascadeFixes` theorem with no counting bridge.
