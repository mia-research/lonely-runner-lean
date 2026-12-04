# TailK fresh-reader review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Accepted Lean evidence

The reviewed files are the current sources with hashes matching their check records:

- `TailKFreshReaderRollingDec3V3.lean`: `0adc2223cb6e870037dc5aef5a74ae28c1c3e5f0b58fe9cea2f690bfeb666238`; check exit 0, five printed axiom rows.
- `TailKFreshReaderRollingDec3V4.lean`: `7dd0cd3bf32068cadf1328eb6e89cf9616ccff17dc233610f187b3fdb7af00b8`; check exit 0, three printed axiom rows.
- `TailKFreshReaderRollingDec3V5.lean`: `e1553104f10ddcff34f13a54ed47502cb194f7af984f478667c32113512f7d49`; check exit 0, two printed axiom rows.

Each row reports only `propext`, `Classical.choice`, and `Quot.sound`. V4 imports V3; V5 imports V3 and the previously checked `TailThirdHandoverV2`. The check records mark the canonical manifest unchanged and record the checked local dependencies. External pinned compiler/package artifacts remain within the stated trust boundary.

## Mathematical review

The return lemma is valid: once a reader has its own opening at scaled phase (N+1/8), any later `InWay` return requires a displacement strictly greater than (3/4) of that reader’s speed. Subtracting the actual intervening travel bounds gives (c(J-H)>7/12) and (f(J-H)>15/28). Since the x opening gives (x(J-H)<1/4), the conclusions (7x<3c) and (15x<7f) follow by exact positive-gap comparison.

The actual-history adapter derives the needed travel bounds from its stated opening identities and incoming ratios. It proves c and f clear at H, then, conditional on both being active again at K, the strict speed separations above. The identities encode the stated b,c,b,f,b,c,b,x prefix; explicit IsMove premises are retained in the theorem statement. This is a local prefix result, not a general rule that every future return occurs or a proof that the cascade terminates.

The K selector result preserves ties: an actual selected reader’s opening is at least as late as each active reader’s opening, using weak inequalities. With c and f both active at K, incoming (7f<3c) rules out f remaining active at c’s selected opening. If f is selected, c either clears at f’s opening or the exact strict alternative (3f<c) holds. If another reader is selected, the theorem only excludes b, x, and 1 from that selected reader, using their separately supplied clear-at-K hypotheses. It does not identify or clear that other reader, and it does not close the branch where c or f is clear at K.

## Scope

These are accepted local lemmas for the named actual-history and active-at-K cases. They do not yet derive the active-at-K return conditions from the raw prefix, handle every possible K selector, or connect the branch to a final per-subject clearance. The subsequent consumer adapter remains separate work.
