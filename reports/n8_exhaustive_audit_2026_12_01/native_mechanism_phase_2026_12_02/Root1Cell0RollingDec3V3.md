Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 Cell0 reduced-tail applicability — V3 accepted scope

[PROVISIONAL: covering] The exact existing open saved `Root1Cell0` is discharged by the actual cascade theorem `cell0_actual_cascade_fixes`. Root accepted `Root1Cell0RollingDec3V2.lean` with exit code 0 and eight printed theorem/helper axiom rows, all containing only standard axioms. The reduced Y-tail premise is derived from Cell0 plus actual `ReachesX` and `YEntry`; no supplied `YTailOKR` guard is assumed.

## Exact cell and result

For the existing root id 1 tuple `(2,2,4,5,7,25)`, ordinal 0 is the strict open sorted domain
`2<g1<9/4`, `2<g2<9/4`, `4<g3<5`, `41/8<g4<6`, `7<g5<8`, `25<g6<26`, and `1<g1<g2<g3<g4<g5<g6`.

On this whole open cell, `cell0_actual_cascade_fixes` proves `CascadeFixes (readings g) (1/8)`. The proof uses the accepted Root1 cell-to-domain join and the accepted reduced-tail assembly. It discharges the Y-tail conditions as follows:

- The two slow-reader Y-return antecedents are impossible because `7g5>49` while `17g1,17g2<153/4<49`.
- At U, `65g2<585/4<175<7g6` clears the first face.
- For the x4 face, direct X5→Y with A→X gives `g4<(17/81)g6<3g6/13`; its G→X route gives `g4<3g6/13` directly. Z→Y contradicts active U. W→Y with A→X gives `g4<(81/385)g6<3g6/13`; its G→X route again gives the direct G bound. Thus `65g4<15g6` whenever U is active at the actual Y entry.

The actual prefixes and entry predicates preserve their strict branch conditions; resulting clearance comparisons include the weak/equality face. The saved cell itself is open: this result does not add its excluded outer tick faces or cover any other saved cell.

## Verification and provenance

- Lean source `Root1Cell0RollingDec3V2.lean`: `cc8820b7bc1537058171e5087746e68afb44d0f8f069331444db569bfc7ffeac`
- Accepted check record `Root1Cell0RollingDec3V2.check_v1.json`: `55bdf5b6ad36766591a0b96c90246de1273e32d9da556c86ecbfc5a1bce77b2e`
- Checked output: `e26174ecc9b3f8f8a421a4c3a9ec33f4983a550add459354ccae3ec82f3c47a3`
- Check log: `23af432ca5dddee9f6620093ed245b643a2377c011e10a006957e8f11bdf5120`

V1 is preserved and uncredited after the failed compile. V2 source and its pending-status V2 note are immutable. No additional arrangements, vectors, populations, or cascade runs were used.
