# Root1 native U-face review

Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

## Reviewed source and acceptance

I reviewed `Root1Slow12RollingDec3V1.lean` at SHA256
`f5d03cac6c47161933748c3886f3b5623c7e772b1279648b6168d8122f1775ea` against
`Root1Slow12RollingDec3V1.check_v1.json`. The record matches the source hash,
reports exit code 0, and contains five theorem footprints, each with only
`propext`, `Classical.choice`, and `Quot.sound`.

## Math and exact scope

The result treats the native U-clearance face `65*g2 ≤ 7*g6` on
`Root1Domain`. From the domain bounds `g6 ≤ 26`, `g5 ≥ 7`, and `g1 ≤ g2`,
the face yields
`17*g1 ≤ 17*g2 ≤ 3094/65 < 49 ≤ 7*g5`. Thus neither slow Y-return
antecedent can occur. When U is selected, the assumed face is its first
clearance condition; the accepted actual-entry helper derives its other
condition from the actual `ReachesX`, `YEntry`, and active-U premises.

The conditional theorem therefore gives `CascadeFixes` for every
`Root1Domain` point on this face. Its pointwise saved-cell corollaries apply
to Cells 2, 3, and 5 while retaining the same face premise. The complementary
face `65*g2 > 7*g6` is not covered, and this result establishes no whole-cell
or global Root1 closure. `[PROVISIONAL: covering]` remains attached to the
saved-cell/domain join.
