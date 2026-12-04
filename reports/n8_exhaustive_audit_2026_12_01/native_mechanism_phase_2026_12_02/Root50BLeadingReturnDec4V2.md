Rules: 1, 6, 7, 8, 13, 15, 18, 22.

# Parent 50: history-refined returns at X

This is exact symbolic analysis on the existing closed parent ordinal 50, tuple `(2,3,4,6,7,25)`, with scaled coordinate `R=8t`; each reported opening `R` corresponds to physical time `R/8`. It reuses the previously accepted actual maximum retention and fresh-entry-strip lemmas. The successor X-selector Lean source is a report-only draft and has not been compiled. No start-to-A visitation is asserted.

## Actual X selector after A→X

Under the actual A guard `7g4<9g3`, the parent gives `g3>14/3`. If x5 is active at X, `15g3<9g5`, so `9g5>70`; meanwhile `17g2≤68`. Therefore the x2 opening `9/g2` is strictly later than x5's `17/g5`. When both are active, x2 wins. There is no B/T equality or x5-selected branch with x2 active on this history. The remaining actual outcomes are: x2→B; x5→T only when x2 is clear; top→Y only when x2 and x5 are clear; or X is fixed. This is a conditional X-stage selector result, not proof that a full start cascade reaches A or X.

## x1 return from B

When B selects `C=9/g1`, x1's active guard `7g2<9g1<9g2` and `g2≥3` force `g1>7/3`. Hence the only possible open active bands at C are:

| Reader | Closed phase range | Active band(s) | Opening(s) |
| --- | --- | --- | --- |
| x3 | `12≤9g3/g1≤135/7` | `15<9g3/g1<17` | `17/g3` |
| x4 | `18≤9g4/g1<27` | `23<9g4/g1<25` | `25/g4` |
| x5 | `21≤9g5/g1≤216/7` | `23<9g5/g1<25` | `25/g5` |
| x6 | `75≤9g6/g1≤702/7` | `79<q<81`, `87<q<89`, or `95<q<97` | `81/g6`, `89/g6`, `97/g6` |

The endpoints of every active interval are clear faces. At B, x3 is clear and `g3<3g1`; if x3 activates at C, the paid fresh-entry strip forces `9<9g3/g2≤15`. Also `g4<3g1`, so any x4 active at B is retained clear at C. An x4 active at C must therefore be a fresh entry, forcing `17<9g4/g2≤23` and x4-clearance at B. Combining the parent range and B phase windows leaves the necessary region `(17,21]` for `9g4/g2`.

If `g5<3g1`, retention/fresh-entry gives the analogous constraint for x5 at C. If `g5≥3g1`, that paid retention hypothesis does not apply. At the B tie `9g5=25g1`, the ratio is `g5=25g1/9<3g1`, so x5 is retained clear at C. No uniform retention bound applies to x6. The actual maximum and ties among active x3/x4/x5/x6 readers remain **NOT UNDERSTOOD**.

## Late x5 return from B

When B selects `D=25/g5`, x0, x2, and x5 are clear at D. The ratio `g1<3g5` holds throughout the parent; thus x1 active at B is retained clear at D. If x1 is active at D, it was clear at B and the fresh-entry strip forces `1<9g1/g2≤7`.

If x3 is active at D, it was clear at B and `g3<3g5`, so fresh entry forces `9<9g3/g2≤15`. If x4 is active at D, `g4<3g5`; retention makes it clear at B, and fresh entry forces `17<9g4/g2≤23`. The remaining D bands are x1 `(7,9)`, x3 `(15,17)`, x4 `(23,25)`, and x6 `(79,81)` or `(87,89)` in the scaled phases `25g_i/g5`. There is no uniform retention bound for x6. The actual D maximum and its ties remain **NOT UNDERSTOOD**.

The note preserves the exact source/input hashes and versioned provenance in the adjacent JSON. These branch filters are not parent closure or a global termination claim.
