Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Independent review: actual U entry and V1 terminal

I reviewed the accepted actual-entry and terminal modules against their
frozen check records:

| Module | Source SHA256 | Declarations |
|---|---|---:|
| `ClaudeRoot1UEntryDec4V1.lean` | `7685ca572515842dd0ea559c9605e1e59f2167c97bfa8d45f4c07bce458206af` | 6 |
| `ClaudeRoot1UEntryDec4TerminalV2.lean` | `d0a3433df05213294822f066705c25c0e709cba1565b5f59b65f04d2eb179011` | 8 |

Both checks exited 0 with source hashes matching their records; all fourteen
printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. Common import `IntegratedNativeResultsV19` is accepted and
includes these exact module records and the accepted V5 slow-landing
consumer.

## Actual U entry and x4 clearance

Under `Root1Domain`, `ReachesX`, `YEntry`, and U activity
`63g5<17g6`, the route inequalities exclude X5 entry on every actual route
and exclude Z entry. W entry is incompatible with the G route and with
F plus A-direct. The surviving actual entry is W with A-direct and the E
guard `7g5<9g4`. These are strict exact inequalities; no residual interval
was asserted reachable.

For either selected slow landing `9/s` with `17s≤7g5` and `7g6<65s`, the E
guard gives `17s<9g4`. The paid actual U-entry face `65g4≤15g6` gives
`9g4<135s/7<23s`, so x4 is clear on the closed lap-2 interval. The
V1-specialized result uses `g1≤g2`; the V2 specialization uses x2’s U
activity. These conclusions keep the physical-time factor `R=8t` intact.

## V1 terminal and remaining scope

When x1 is active at U, the accepted V5 lemma clears all V1 readers except
x4, and the actual-entry result clears x4. The cascade therefore follows
the actual U→V1 move and fixes at V1. The family consumer weakens only the U
tail clause for the x1-clear-at-U case, preserving the other Y-tail clauses.

The V2 branch with x1 clear at U and x2 active remains separate. This
review does not claim the fresh x1 landing at V2, strictness or nonemptiness
of the discharged family case, Root1 closure, or a full n=8 proof.
