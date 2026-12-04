Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Independent review: U to slow landing

I reviewed frozen `Root1USlowLandingRollingDec3V5.lean`, source SHA256
`77163d134f28c6d000673acfd1e3afae00339168065bafdfe62f5c8389f9f531`, against
its accepted check record. The check exited 0; all six declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The earlier V1, V2, and V4
records contain `sorryAx` and receive no credit.

The bound helpers retain the needed actual landing restrictions: x5/x6
clearance uses `s≤g2`, and the x4 phase helper uses `s≤3`. Under `17g2≤7g5`,
`63g5<17g6`, and the selected-slow condition `7g6<65s`, their exact reading
ranges are `17s≤9g5≤23s` and `81s≤9g6≤87s`; x2 at V1 lies in
`9g1≤9g2≤15g1`. For x4 the upper bound is `9g4<23s`; the lower bound
`15s≤9g4` uses both `g4≥5` and `s≤3`. Equality at clearance faces stays on
the clearance side.

The actual V1 theorem takes `Root1Domain`, `ReachesX`, `YEntry`, x2 active at
Y, U active at Y, and the actual V1 selector condition. It derives the
U-entry x4 face internally, proves all other readers clear at `9/g1`, and
returns either a fixed V1 or the actual unique x4 move to `17/g4`. This does
not resolve a later x4 landing, and it makes no claim for the V2 branch with
x1 clear at U. The `[PROVISIONAL: covering]` tag is retained for the local
window-clearance step.
