Rules: 1,7,8,9,13,15,16,17,18,20,22.

# Fresh outsider return at J, Dec. 3 (v3)

Version note: V1 and V2 are preserved. V3 updates artifact names and the checked status after the V4 helper and event adapter passed isolated Lean checks. No Lean source was edited after those checks.

## Scope

This continues the H-outsider `x` after the accepted `b,c,b,f,b,c,b` selector trace, in the branch where `x` is clear at `G` and active at `H`. It studies the later face where the old `b` setter is active again at `J=nextOpening(x,H)`. It does not reopen the paid active-at-G-and-H branch.

The local actual word is `G→H` selected by `b`, `H→J` selected by `x`, then `b` active at `J`. The accepted prefix supplies `1/8<H<91/228`; the event adapter derives the upper endpoint from actual `E→F(b)→G(c)→H(b)` identities, `E<1/3`, `b>19`, and `c>19/3`.

## Forced return profile

The finite-set proof in `TailThirdHandoverV2.repeated_first_late_fresh` is the repeated-first mechanism with actual event times. The new helper applies that mechanism to `b,x` at `G,H,J`:

- `b`'s own opening at `H` and its return at `J` give `b(J−H)>3/4`.
- `x`'s own opening at `J` gives `x(J−H)<1/4`.
- Therefore `3x<b`.
- `b`'s opening gap `b(H−G)<1/4` then gives `x(H−G)<1/12`.
- Since `xH` is in the opening window around an integer `L`, this yields `xG>L−5/24`. If `xG>L−1/8`, `x` would be active at `G`; its next opening there equals `J`, contradicting the actual `G→H` maximum because `J>H`. Hence `xG≤L−1/8`.

With `K=L−1`, the exact phase face is `K+19/24<xG≤K+7/8`. The lower edge is strict; the upper edge is closed, so equality belongs to the clear-at-G face. This is the same late-fresh repeated-first signature as the accepted finite tail proof, not the active-at-G pair-return mechanism. The argument does not depend on whether `x` was active at `E` or `F`: its exact input is activity at `H` and the actual `b` maximum at `G`.

## Next actual selection at J

At `J`, `x` is clear at its own opening. From `x(J−H)<1/4`, `x≥1`, and `H<91/228`, we obtain `1/8<J<37/57<7/8`. The saved `NoFirstClear` condition forces an actual maximum-selected reader `q` at `J`. The anchor `1` is clear there, and `q` is distinct from `x` and `1`. Since `b` is active at `J`, the actual maximum relation gives the weak comparison `nextOpening(b,J)≤nextOpening(q,J)`; equality remains a tie case. `q` may be `b`; the result does not assert a new outsider at `J`.

This does not claim `c` or `f` is clear at `J`, nor does it force which reader `q` wins. The next comparison is recorded only for the active readers at `J` through `IsMove`.

## Checked artifacts

- [TailFreshOutsiderRollingDec3V4.lean](TailFreshOutsiderRollingDec3V4.lean), theorem `N8Review.TailFreshOutsiderRollingDec3V4.b_return_at_J_forces_late_x_and_next_move`, passed isolated check with exit code 0. Its `.check_v1.json` records source SHA-256 `87c1636144d7bcc6d2b069aef806c99a68400da65f9b871ec1eba768cf72a462`; all five theorem/helper axiom rows report only `propext`, `Classical.choice`, and `Quot.sound`.
- [TailFreshOutsiderRollingDec3EntryV4.lean](TailFreshOutsiderRollingDec3EntryV4.lean), theorem `N8Review.TailFreshOutsiderRollingDec3EntryV4.actual_bcf_history_b_return_forces_late_x`, passed isolated check with exit code 0. Its `.check_v1.json` records source SHA-256 `1e46457be389a737366343bebf5e5af854019e0f59385dac2af99ec4dfb1d4b0`; both theorem/helper axiom rows report only `propext`, `Classical.choice`, and `Quot.sound`.
- The physical-only `NativeTwoSetterPacket.old_setter_return_late` is not imported or applied; the proof reuses the report's exact finite-set return algebra. The adapter connects it to the actual normalized event word and `IsMove` comparisons.

## Remaining unknown face

The complementary `J` face, `¬InWay b J`, remains **NOT UNDERSTOOD**. The current derivation does not classify whether `c` or `f` is active at `J`, or which later profile applies when `b` does not return. No universal outsider continuation or cascade closure is claimed. Even in the proved face, the next selector `q` can be `b`; its later interaction is open.
