Rules: 1, 7, 8, 9, 13, 15, 16, 18, 22.

# Root1 residual after X: report v1 (Claude, 2026-12-03)

Report-only. Grade key: **[DRAFT-L]** = Lean statement with complete proof script, **not compiled**; root owns the compiler, and it becomes [L] only on root acceptance. **[DERIVED]** = exact hand derivation, not in Lean. No cascade, sweep, population, generator or compiler run. Exact rationals only. Scaled time R = 8t. The accepted `ClaudeRoot1Dec3HandoverV1` / `ResidualStepV1` results (46+4 declarations) are reused, not reopened.

## Files (import chain in order)

- `ClaudeRoot1NextDec3SelectorV1.lean` (10 theorems): X selector, one-step prepend, actual prefix to X.
- `ClaudeRoot1NextDec3LandingV1.lean` (20): Z, W and Y phases and moves.
- `ClaudeRoot1NextDec3TailV1.lean` (5): moves out of Y and the Y fixed point.
- `ClaudeRoot1NextDec3AssemblyV1.lean` (7): V1/V2/U fixed points, compositions, extended family theorem.
- `ClaudeRoot1NextDec3CheckV1.py`: exact Fraction checks (domain constants; two open regions showing the V2 and V1 branches are nonempty). **Owed: root run** (no shell here); every row was checked by hand.

Every theorem has `#print axioms`. None of the new proofs uses `exists_fixed_of_lonely`.

## Main statement [DRAFT-L]

`ClaudeRoot1NextAssembly.rn_root1_cascade_fixes_ext :`
`Root1Domain g → (ReachesX g → ¬XClear g → YEntry g → YTailOK g) → CascadeFixes (readings g) (1/8)`

- `YEntry g`: the actual word out of a blocked X lands at Y = 17/g5, directly or via Z or W (exact disjunction, below).
- `YTailOK g`: clearance required only at the point the actual step out of Y selects: `VClear1` when x1 returns, `VClear2` when x2 returns, `UClear` when x6 is on lap 8.
- This extends the accepted `root1_cascade_fixes` (the `XClear` case is reused verbatim). It is **conditional**, not Root1 closure.

The residual part alone: `rn_residual_cascade_fixes : Root1Domain g → ReachesX g → ¬XClear g → (YEntry g → YTailOK g) → CascadeFixes`, entered through `rn_prefix_to_X` (the accepted S→E(→F)→A(→G)→X steps) and `rn_fixes_of_step`.

**Branches resolved with no extra hypothesis** (beyond being in the branch): X→Z fixed, X→W fixed, X→Z→Y fixed, X→W→Y fixed, X→(Z/W)→Y→W fixed, and the Y fixed point. This generalises `BoxXY` to the whole continuous branch where Y is clear.

## Selector at X (active candidates only) [DRAFT-L `rn_X_selector`]

x0..x4 are clear at X on all Root1 (accepted). Candidates:

| reader | band at X | next opening |
|---|---|---|
| x5, lap 2 | `15g3 < 9g5 < 17g3` (`X5Band`) | Y = 17/g5 |
| x6, lap 6 | `47g3 < 9g6 < 49g3` (`ZBand`) | Z = 49/g6 |
| x6, lap 7 | `55g3 < 9g6 < 57g3` (`WBand`) | W = 57/g6 |

The two x6 bands are disjoint. Y > Z on all Root1 (`49g5 ≤ 392 < 425 ≤ 17g6`). Y versus W is decided by `17g6` versus `57g5`; at equality the two values coincide and the selector assigns the tie to Y. Exact split:

1. `X5Band ∧ (WBand → 57g5 ≤ 17g6)` → Y.
2. `¬X5Band ∧ ZBand` → Z.
3. `WBand ∧ (X5Band → 17g6 ≤ 57g5)` → W.

## Landings (rule 22: feature, forcing, same/different)

**Z = 49/g6** [DRAFT-L]. Feature: the Z band puts x3 just past lap 1 exit (`49g3/g6 ∈ (9, 9·49/47)`). Clear: x0..x4, x6. x5 is blocked iff `15g6 < 49g5` (lap 2), so Z→Y; otherwise Z is fixed. On this branch `9g5 < 17g3` follows from the Z band (`17g3 > 17·225/49 > 72 ≥ 9g5`).

**W = 57/g6** [DRAFT-L]. Clear: x0..x4, x6 (given `9g6 ≤ 57g3`, i.e. W after X). x5 blocked iff `57g5 < 17g6` (lap 2), so W→Y; otherwise W is fixed. In the W branch, x5 blocked at W is exactly the complement of the condition under which W beat Y at X. `9g5 < 17g3` follows from `57g5 < 17g6` and `9g6 < 57g3`.

**Y = 17/g5** [DRAFT-L]. Given `9g5 ≤ 17g3` (holds on all three entries), x0, x3, x4, x5 are clear. Blockable:

- x1 and x2 on lap 1 (`7g5 < 17gi`, opening 9/gi). **This is where the slow readers return.** Feature: `gi > 7g5/17 ≥ 49/17`, so it needs `g5 < 51/7` and `gi` near 3.
- x6 on lap 7 (`55g5 < 17g6 < 57g5`, opening 57/g6) or lap 8 (`63g5 < 17g6`, opening 65/g6).

Actual step out of Y [DRAFT-L], latest active opening:

| condition | step | why it is the latest |
|---|---|---|
| x1 blocked | V1 = 9/g1 | `9/g1 ≥ 9/g2`; `57g1, 65g1 ≤ 195 < 225 ≤ 9g6` |
| x1 clear, x2 blocked | V2 = 9/g2 | `65g2 ≤ 195 < 225 ≤ 9g6` |
| x1, x2 clear, x6 lap 7 | W = 57/g6, then **fixed** (always) | unique blocker |
| x1, x2 clear, x6 lap 8 | U = 65/g6 | unique blocker |
| none | fixed at Y | |

**V2 = 9/g2 and V1 = 9/g1** [DRAFT-L fixed points]. R ∈ [3, 3.125). Automatically clear given the return: x0, x5 (lap-2 window), x2 at V2 (and x1, x2 at V1). `VClear2` = x1 clear or tied (`9g1 ≤ 7g2 ∨ g1 = g2`) ∧ x3 in `[9,15]` (`9g3 ≤ 15g2`) ∧ x4 off lap 2 (`¬(15g2 < 9g4 < 17g2)`) ∧ x6 off lap 10 (`¬(79g2 < 9g6 < 81g2)`). `VClear1` is the same for g1, without the x1 clause. The x1 tie at V2 is the same closed-value tie as x3 at A in the accepted file.

**U = 65/g6** [DRAFT-L fixed point]. `UClear` = `65g2 ≤ 7g6` (x1, x2 clear) ∧ `65g4 ≤ 15g6` (x4 off lap 2).

**Same mechanism.** Every handover in this residual is the native max rule applied to the latest-opening blocked reader at its lap exit. Setter sequence: x5 (E), x4 (A), x3 (X); then x5 on lap 2 (Y) or x6 on lap 6/7 (Z/W); then x2 or x1 on lap 1 (V2/V1), or x6 on lap 7/8 (W/U). No new law.

## Nonempty branches [DERIVED, script owed]

- V2 branch (S→E→A→G→X→Y→V2, fixed): open box `g1∈(11/5,23/10)`, `g2∈(119/40,299/100)`, `g3∈(107/25,431/100)`, `g4∈(142/25,143/25)`, `g5∈(719/100,721/100)`, `g6∈(25,626/25)`.
- V1 branch: the same box with `g1∈(119/40,149/50)`, `g2∈(149/50,299/100)`.
- The U branch is reachable only through W→Y (lap 8 at Y needs `g5 < 17·26/63`, which excludes the X5Band and Z entries) [DERIVED]; no box is given.

## NOT UNDERSTOOD (exact)

The remaining set is `ReachesX ∧ ¬XClear ∧ YEntry ∧ ¬YTailOK`, three branches. For each: (i) feature, (ii) next actual step [DERIVED], (iii) same mechanism. The landing after that step is NOT UNDERSTOOD.

- **x1 returns, `¬VClear1`.** Possible blockers at V1: x3 on lap 2 (`9g3 > 15g1`; needs `g3 > 4.8`, possible only on the Z entry), x4 on lap 2 (opening 17/g4), x6 on lap 10 (opening 81/g6). Ordering: `17/g3 > 17/g4` and `17/g3 > 81/g6` on all Root1; 17/g4 against 81/g6 depends on the point.
- **x2 returns, `¬VClear2`.** Additionally x1 can be blocked at V2 (opening 9/g1): the ladder continues x2→x1. 9/g1 against 17/g3 or 17/g4 depends on the point.
- **x6 lap 8 at Y, `¬UClear`.** x1/x2 on lap 1 (openings 9/gi) or x4 on lap 2 (opening 17/g4).

No isolation failure is asserted for any of these.

## Scope

- No saved-residual-cell membership, coverage or count is claimed. That join belongs to the band worker.
- No population or proof-gap count is claimed.
- Owed: root compilation and axiom prints for all four drafts, and the root run of the check script.
