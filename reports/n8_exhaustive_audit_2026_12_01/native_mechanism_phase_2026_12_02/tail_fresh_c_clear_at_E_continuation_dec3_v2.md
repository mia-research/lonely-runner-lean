Rules: 1, 8, 9, 13, 15, 16, 18, 22.

# Fresh-f at C, c clear at E: actual continuation

## Exact scoped result

This result covers the repeated-setter prefix `T=1/8 → B` by b, `B → C` by c, `C → D` by b, and `D → E` by f, with each arrow the actual full-set maximum-selected cascade move. It assumes the recorded late c phase, `3c<b`, f clear at C (fresh there), and c clear at E. The accepted entry derivation gives `19/3<c`, `19<b`, `D<227/1064`, `1/8<E<1/3`, and an actual next selector at E other than c, f, or the unit anchor. Thus at E the selector is b or an outsider.

If b is selected at E, b is still in Way after its own opening at D. The opening/return gap laws give `b(E−D)>3/4`, while f's D→E exit gives `f(E−D)<1/4`; hence `3f<b`. At `F=nextOpening(b,E)`, f advances by less than `1/12` from its own opening at E. b and f are clear at F; the unit anchor is clear because `F<79/228`.

If c is clear at F, noBand forces an outsider selector at F. If c is active at F, the actual event adapter uses c's own opening at C and the two intervening b openings. It gives `c(D−C)<1/12`, `c(F−E)<1/12`, and `c(F−C)>3/4`; with `f(E−D)<1/4`, this forces `c(E−D)>7/12` and therefore `7f<3c<b`. At F, b, f, and the anchor are clear, so the actual next selector is c or an outsider. An outsider resolves at F.

If c is selected, set `G=nextOpening(c,F)`. Here `G<22/57`; c is clear at its own opening, f advances less than `3/28`, and the anchor is clear. If b is clear at G, noBand forces an outsider at G. If b is active, the actual selector is b or an outsider; an outsider resolves at G. If b is selected, set `H=nextOpening(b,G)`. Then `H<91/228`; b is clear at its own opening. c advances less than `1/12` from its opening at G, and f's total advance from E through H is less than `23/84+1/12=5/14<3/4`, so c, f, and the anchor are clear. NoBand forces an outsider at H.

The forced selector tree is therefore: outsider at E; or b at E followed by outsider at F; or c at F followed by outsider at G or b at G followed by outsider at H. The actual maximum choice is retained at every node, including ties. The bounds on F, G, and H are local endpoint facts supporting the saved noBand premise, not a move budget.

## Evidence and limits

Accepted report-level Lean artifacts: `TailFreshAtEGapRatioDec3V1` proves the exact shared-gap implication; `TailFreshAtEGapRatioDec3V3` ties it to the actual openings and return events; `TailFreshClearEntryDec3V2` supplies the normalized actual-prefix entry and E bounds; `TailFreshClearAtESelectorDec3V4` proves the b-selected F/G/H tree; and `TailFreshClearJoinDec3V4` joins the entry selector with that tree. Their isolated checks exit 0 and their printed theorem footprints use only `propext`, `Classical.choice`, and `Quot.sound`.

This is conditional on the stated repeated-b prefix, late phase, `3c<b`, fresh-f-at-C condition, and c clear at E. It resolves that c-clear-at-E branch through the next outsider. The separate c-return-at-E branch has its own accepted `TailFreshSlowReturnResolutionV12` result under its explicit return premise; together these do not close every fresh-origin branch, all comparable-tail consumers, or universal n8 closure. The conclusions are report-level applications of checked modules, not a new theorem in active library source.
