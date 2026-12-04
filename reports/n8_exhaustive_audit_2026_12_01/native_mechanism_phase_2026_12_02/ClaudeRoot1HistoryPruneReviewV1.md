Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Independent review: actual-prefix tail pruning

I reviewed `ClaudeRoot1HistoryPruneDec3V2.lean` and
`ClaudeRoot1HistoryPruneDec3ComposeV2.lean` against their check records and
the corrected `ClaudeRoot1HistoryPruneDec3ReportV2.md`. The source hashes
match (`50156776…575973b1` and `d5e08880…05f1959c`); both checks exited 0.
All twelve printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

The exact `ReachesX` E/F split supports four windows excluded on every
actual branch: `g4=5`/W4a at V1, X6Wb at X4, fresh-V1 x5 lap 4, and fresh-V1
F6c. X5W at X4 is excluded only on E; on F it remains a possible residual
window. The source keeps that distinction in its premises. The dropped-tail
forward implication needs `ReachesX`; the converse from `YTailOKF` to
`YTailOKP` is unconditional. The resulting consumer theorem remains
conditional on `YTailOKP` under the actual `ReachesX → ¬XClear → YEntry`
prefix.

The E/F inequalities and strict/closed faces were checked against the
definitions. In particular, F6c uses `5049=9·561<5439=111·49`, and the
fresh x5-lap4 contradiction and X6Wb exclusions preserve their strict
window boundaries. The corrected report replaces the earlier V1 count of
five global exclusions and its decimal approximations with four global
exclusions plus the E-only X5W and exact rational endpoints.

The surviving interval rows are algebraic possibilities under the listed
local conditions, not claims of reachability from the full cascade prefix.
This is an actual-prefix pruning of supplied tail conditions, not a proof
that every remaining tail condition is reachable or discharged; Root1 and
the broader n=8 proof remain open.
