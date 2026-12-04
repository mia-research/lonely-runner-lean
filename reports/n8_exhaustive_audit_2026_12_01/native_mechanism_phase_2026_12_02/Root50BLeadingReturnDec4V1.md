Rules: 1, 6, 7, 8, 13, 15, 18, 22.

# Parent 50: B maximum and two return branches

Use scaled `R=8t`; each physical time is `R/8`. The saved parent is ordinal 50, `(2,3,4,6,7,25)`. This note is exact symbolic branch analysis on the closed parent; it adds no vectors, tests, populations, or cascade runs. Full input hashes, seven B phase guards and the source row identity are recorded in the adjacent JSON.

## B maximum when x1 or late x5 is active

The active openings at `B=9/g2` are x1 `9/g1`, x4 `17/g4`, early x5 `17/g5`, late x5 `25/g5`, and x6 `57/g6`, `65/g6`, or `73/g6`, each under the corresponding strict phase band listed in the JSON. If x1 is active, `9/g1≥3`; if late x5 is active, `25/g5≥25/8>3`. Every other listed opening is strictly below 3 by the parent bounds. Thus when either leading reader is active, the actual maximum is among those active leading openings only. If both are active, x1 wins iff `9g5>25g1`, late x5 wins iff `9g5<25g1`, and equality `9g5=25g1` is retained as a tie. If neither is active, the maximum is among the remaining active x4/early-x5/x6 openings, or B is fixed if none is active.

## x1 return

If the actual B selector chooses `C=9/g1`, x0, x1, and x2 are clear at C. For x2, the B1 phase `7g2<9g1<9g2` gives `9<9g2/g1<81/7<15`. Ten phase bands remain possible for x3–x6. Their exact conditions and next openings are in the JSON; the maximum among them and its tie faces are **NOT UNDERSTOOD**. The open parent-50 cells are outside whole Root1/Root2/SlowCore domains, so an x1 return does not itself match those paid mechanisms.

## late x5 return

If late x5 actually wins, `D=25/g5`; x0, x2, and x5 are clear. Five phase bands remain for x1, x3, x4, and x6. The actual next maximum and downstream clearance remain **NOT UNDERSTOOD**, separately from the x1-return branch.

No start-to-A or whole-parent closure claim is made. The phase guards are branch conditions on one saved parent, not new types.
