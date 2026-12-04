Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Parent 50: X selector and B landing

**Scope:** saved root ordinal 50, tuple `(2,3,4,6,7,25)`, and the eight existing sorted open cells. The exact cell rows and source provenance remain in `Root50BSelectorDec4V1.json`. This checkpoint records only a branch analysis; it adds no vectors, samples, or cascade run.

Use scaled `R=8t`. On the branch where x3 is active at `A=9/g4`, the actual move is `A→X=9/g3`. At X, the active-reader candidates and their openings are exactly x2: `7g3<9g2<9g3`, `B=9/g2`; x5: `15g3<9g5<17g3`, `T=17/g5`; and x6: `47g3<9g6<49g3`, `Y=49/g6`. Readers x1, x3, x4 are clear there. Parent bounds give `Y<B` and `Y<T`; therefore the actual X selector retains the B/T ordering and tie face `9g5=17g2`. If x2 and x5 are clear, an active top reader selects Y; if all three are clear, X is fixed. Start-to-A visitation is not claimed.

At B, x0, x2, x3 are clear. The actual step is fixed or set by x1, x4, x5, or x6. Exact active bands are x1 `(7g2,9g2)`, x4 `(15g2,17g2)`, x5 `(15g2,17g2)` or `(23g2,25g2)`, and x6 `(55g2,57g2)`, `(63g2,65g2)`, or `(71g2,73g2)` for the scaled products `9gi`. Their corresponding openings are respectively `9/g1`, `17/g4`, `17/g5` or `25/g5`, and `57/g6`, `65/g6`, or `73/g6`. The draft preserves actual maximum selection and ties. It does not yet compare all simultaneous B openings or establish the next clearance/forcing. That continuation remains **NOT UNDERSTOOD**.

Root2’s exact X arithmetic is reused, but its whole-parent consumer requires `g2≤3`; the saved open cells here have `g2>3`. Root1/SlowCore require `g4≤6`; the open cells have `g4>6`. No paid whole-domain theorem applies to these cells yet.

Drafts pending root compile/review: `Root50BSelectorDec4V3.lean`, `Root50XActualSelectorDec4V5.lean`, `Root50BPhaseWindowsDec4V4.lean`. The seven B bands are phase guards, not seven new arrangement types.
