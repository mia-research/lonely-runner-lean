Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Independent review: fresh x1 landing at V1f

I reviewed the frozen `ClaudeRoot1X4FreshRollingDec3PhaseV2.lean` and
`ClaudeRoot1X4FreshRollingDec3ComposeV2.lean` against their accepted check
records. The source hashes match (`f7c7132d…cbcedef` and
`1d0a3ccc…3f61c63`); both checks exited 0. All 16 printed declarations use
only `propext`, `Classical.choice`, and `Quot.sound`.

The phase derivation uses the specified actual local word
Y → V2 → X4 → V1f=9/g1. The fresh bound `9g1≤7g2` is kept distinct from the
older V2 recapture bound. The exact reading ranges and lap windows follow
from the stated inequalities; in particular, the x5 upper endpoint is
`23409/735`, and equality at the listed window boundaries is assigned to
clearance. The phase theorem says V1f is fixed under `V1fClear`; it does not
prove that those clearance conditions follow from the full ReachesX prefix.

The composition is correctly conditional. `rf_X4_fixes_fresh` discharges
the X4 landing only under `V1fClear`; `rf_X4_fixes_all` uses the explicit
split `X4TailF`; and the residual theorem still takes `YTailOKF`. Nothing
here closes Root1 or the remaining X4/Y-tail branches.

Reachability pruning is separate work. Interval nonemptiness in the phase
report is not evidence that a window is reachable from the full
`ReachesX → ¬XClear → YEntry` history. The later HistoryPrune modules must
be reviewed and checked before removing the F6c/x5-lap4 cases from the
actual fresh branch. Their own accounting must distinguish globally
excluded windows from the x5-lap3 exclusion that applies on E only.
