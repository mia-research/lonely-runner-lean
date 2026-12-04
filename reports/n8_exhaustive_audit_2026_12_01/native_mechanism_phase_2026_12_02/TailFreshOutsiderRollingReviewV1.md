# Fresh outsider return-at-J review

Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

## Reviewed files and checks

I reviewed `TailFreshOutsiderRollingDec3V4.lean` at SHA256
`87c1636144d7bcc6d2b069aef806c99a68400da65f9b871ec1eba768cf72a462` and
`TailFreshOutsiderRollingDec3EntryV4.lean` at SHA256
`1e46457be389a737366343bebf5e5af854019e0f59385dac2af99ec4dfb1d4b0`.
Their check records match these hashes, report exit code 0, and show five and
two theorem/helper footprints respectively, each with only `propext`,
`Classical.choice`, and `Quot.sound`.

## Mathematical review and exact branch

The event adapter supplies the normalized actual history
`E→F(b)→G(c)→H(b)→J(x)`, with each endpoint identity and each `IsMove` explicit.
It derives `1/8 < H < 91/228` from the earlier event gaps and speed bounds.
The helper is restricted to the later branch where `x` is active at `H`,
`J` is its next opening, and the earlier setter `b` is active again at `J`.

At that return, `b`'s opening at `H` and recapture at `J` imply
`b(J−H)>3/4`; `x`'s opening at `J` gives `x(J−H)<1/4`. Hence `3x<b`.
Combining this with `b(H−G)<1/4` yields `x(H−G)<1/12`. If `xH` is in the
opening window around integer `L`, the actual maximum at `G` rules out
`xG>L−1/8`: otherwise `x` would already be active at `G` with next opening
`J>H`. The resulting exact late phase is
`K+19/24 < xG ≤ K+7/8`, where `K=L−1`; the upper equality is included in
the clear-at-G side.

At `J`, `x` is clear at its own opening and the endpoint bound gives
`1/8<J<37/57<7/8`. `NoFirstClear` therefore forces an actual next maximum
move. The anchor is clear, and the selected reader `q` differs from `x` and
the anchor. Since `b` is active at `J`, actual max selection yields the weak
comparison `nextOpening(b,J) ≤ nextOpening(q,J)`, preserving ties. The result
allows `q=b` and does not classify its subsequent interaction.

This is only the `b`-returns-at-`J` subcase of the `H`-outsider continuation.
It does not prove a new outsider at `J`, clearance of `c` or `f` there, the
complementary `b`-clear-at-`J` case, or full tail/cascade closure. The result
uses exact normalized readings and actual `IsMove` history; it makes no
physical-lift or imported coverage claim.
