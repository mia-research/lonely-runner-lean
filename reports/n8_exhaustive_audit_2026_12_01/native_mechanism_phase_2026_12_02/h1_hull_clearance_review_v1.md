# Source review: `H1HullClearanceV1.lean` — v1

Rules: 1, 8, 13, 15, 18, 20, 22. Read-only mathematical/type review of the current source snapshot. The isolated compiler is running in the audit worker; no Lean command was run, and this note makes no compile or axiom-check claim.

## Finding

No substantive defect was found in the stated hull or endpoint-clearance propositions on source review. The positive and negative endpoint statements are correctly conditional on the closed h1 side inequalities, and `hull_clear_point` includes the transition plane. The theorem types establish a simultaneous clear point for the seven abstract readings. They do **not** assert that a supplied cascade prefix reaches that point or that it is the first landing; the file header states this limitation accurately.

## Proposition and endpoint checks

`Hull` pins `g 0=1` and records the seven exact closed intervals used by Batch 6: `g1∈[99/32,201/64]`, `g2∈[237/64,15/4]`, `g3∈[67/16,17/4]`, `g4∈[167/32,21/4]`, `g5∈[7,225/32]`, and `g6∈[2339/64,1175/32]`. The bounds imply strict coordinate order and positivity; the statements do not accidentally assume an extra generic-position or strict-side condition.

For positive side `7g4≤g6`, the theorem tests the closed windows at `R=49/g6`, namely `g_i R/8∈[k_i+1/8,k_i+7/8]` for `k=[0,0,0,0,0,1,6]`. Multiplying through by the positive denominator gives integer-scaled windows `[1,7]`, `[9,15]`, and `[49,55]`; the only side-sensitive upper face is `49g4/g6≤7`, equivalent to the stated side condition. The common hull supplies the remaining faces.

For negative side `g6≤7g4`, the theorem tests `R=17/g4` with `k=[0,1,1,1,2,2,14]`. The scaled windows are `[1,7]`, `[9,15]`, `[17,23]`, and `[113,119]`; the side-sensitive top face is `17g6/g4≤119`, equivalent to `g6≤7g4`. Hull bounds supply the remaining faces.

At `h1=0` (`g6=7g4`), both side hypotheses hold. The positive endpoint is `49/g6=7/g4`, and the negative endpoint is `17/g4`; they are distinct clear points, each with its own lap vector. `hull_clear_point` selects the positive case at equality, while the negative endpoint theorem still covers equality as a separate valid clear-point statement. No tie is omitted.

The existence theorem’s output type is exactly `∃R, 1≤R ∧ R≤7 ∧ ∀i, 1/8≤distInt(g_i(R/8))`. The clear intervals in `Fresh.Localisation.clear_of_window` are closed, so the transition faces are included. The `R∈[1,7]` bounds follow from the stated hull and positive denominators; the theorem does not claim a unique witness.

## Scope boundary

This is an abstract endpoint clearance result for each vector satisfying `Hull`. It contains no `IsArrangement`, subject, `cascadeSeq`, supplied-prefix, no-overshoot, or first-landing hypothesis/conclusion. Thus the correct reading is “a clear point exists in `[1,7]`,” not “the actual cascade lands there.” Any physical arrangement application must separately identify its normalized positive disparity vector and invoke the proper arrangement/cascade bridge. The separate h1 handover report supplies its own actual-step derivation and should not be inferred from this lemma alone.

## Status

- **Source reviewed:** exact hull, side equivalences, lap vectors, closed endpoint bounds and result types.
- **Derived arithmetic:** consistent with the recorded batch-6 bounds and the source’s `clear_of_window` interface.
- **Lean:** not run or checked by this reviewer; do not promote to compiler-checked or axiom-checked status based on this review.
- **Edits:** none to the Lean source.
