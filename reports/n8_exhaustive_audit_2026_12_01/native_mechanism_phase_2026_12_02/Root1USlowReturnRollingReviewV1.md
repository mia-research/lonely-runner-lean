# Root1 actual U slow-return review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Reviewed source and acceptance

I reviewed `Root1USlowReturnRollingDec3V2.lean` at SHA256
`daea4651c87ab33889af21faceabd7e58952c5b90513aaf081e17599f0df576d` against
`Root1USlowReturnRollingDec3V2.check_v1.json`. The record matches the source
hash, reports exit code 0, and has eight theorem footprints, each containing
only `propext`, `Classical.choice`, and `Quot.sound`.

## Math and actual path

The result assumes the actual Root1 path reaches X and Y; at Y, x1 and x2
are clear, and x6 is active in its lap-8 window. The accepted Y selector then
moves to `U=65/g6`. Under the complementary x2-active face
`7*g6 < 65*g2`, `actual_Y_to_U_then_slow_handover` proves the actual move at
U:

- If `7*g6 < 65*g1`, both x1 and x2 are active. Since `g1≤g2`, x1's opening
  `9/g1` is latest, with the tie `g1=g2` retained.
- If `65*g1≤7*g6`, x1 is clear at U, including the equality boundary, and
  x2's opening `9/g2` is the unique remaining blocker.

The theorem also derives the shared Y-core x3-clearance condition from the
actual `YEntry` alternatives and obtains U's x4 clearance from the accepted
actual-entry helper. At either slow landing `s=g1` or `s=g2`, x3 is clear:
the X5 and W cases give the exact upper face `9*g3≤15*s`; the Z case is
incompatible with simultaneous Z-to-Y and U-active guards. The Root1 domain
gives the lower clearance face.

## Scope and unresolved work

This checks only the actual Y→U handover, the selected U→V1/V2 move, and x3
clearance at that slow landing. The slow-reader complement under
`65*g2≤7*g6` is outside this result. The later V1/V2 selector and x4/x5/x6
clearances or handovers remain unresolved. No fixed-point, whole-Root1,
saved-cell, physical-lift, or universal n=8 closure claim follows.
