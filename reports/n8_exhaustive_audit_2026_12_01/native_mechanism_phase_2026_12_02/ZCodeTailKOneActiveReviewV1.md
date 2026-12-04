# Independent review: one-active-at-K branches V2

Rules: 1, 7, 8, 13, 15, 16, 18, 22.

## Accepted checks

- `ZCodeTailKOneActiveDec4CoreV2.lean`, SHA-256 `f7f969d4e471eddeb46fd5a0aacb66a6183fe4eb57d86d6349a48e98084c58ef`: exit 0; 14 declarations, each with only `propext`, `Classical.choice`, `Quot.sound`.
- `ZCodeTailKOneActiveDec4CasesV2.lean`, SHA-256 `47833ddd33fe23b37623b35fd910296fb1583fe944fbe2c2a262af77e70afb37`: exit 0; six declarations, standard three axioms.
- `ZCodeTailKOneActiveDec4JoinV2.lean`, SHA-256 `97864ba59a2d1d05125e1104948a2de4d8b7fb05667b1aaf5b9212f9ce0a2b0b`: exit 0; both raw/normalized join declarations, standard three axioms.

## Independent math and FRAME review

The `f`-only case is exactly `¬InWay c K ∧ InWay f K`. Its `15x<7f` separation is derived from the active f history, and `5x<c` follows with the already-paid `7f<3c`; the proof does not import the both-active comparison. The active-only maximum is `nextOpening f K ≤ nextOpening r K`. If r is not f, the other named readers are clear at K and r is a genuine outsider there. If r=f, the exact actual move tree through L, M, N, and possible fresh c re-entry at M₂/N₂ keeps only active readers in each selector and retains ties. Each leaf reaches a genuine outsider at an actual opening inside `(1/8,7/8)` (latest bound `321/380`). This branch is resolved through the outsider step, not through the outsider’s later cascade continuation.

The `c`-only case is exactly `InWay c K ∧ ¬InWay f K`. It derives `7x<3c` from c’s active-at-K history; it does not borrow `15x<7f`. Its maximum comparison is `nextOpening c K ≤ nextOpening r K`. A non-c selector at K is a genuine outsider. If c is selected, the tree retains the three documented fresh-f/return leaves A1, A2, and A3 with their own exact entry/separation conditions; it does not claim those leaves reach outsiders. The endpoints and `NoFirstClear` use stay within the stated open interval, with ties preserved.

The raw-prefix join consumes the checked B…J producer and carries its actual q=b, K, and r witnesses into the conditional one-active branches. It does not assert that one of the two one-active predicates always holds: both-active, neither-active, q≠b, and other upstream branches remain outside this result. Its normalized adapter uses the saved no-band implication and monotonicity with pinned `g 0=1`; it is not a physical arrangement or universal-membership theorem.

## Scope

This is an accepted exact continuation for the two conditional one-active-at-K cases. The f-only case forces an actual outsider; the c-only case retains A1–A3 as the next cases. Later outsider interactions, other K/J prefixes, physical normalization and global n=8 closure remain separate. No point trial, new population, time floor, or move budget is used. Earlier V1 drafts are not credited by this review.
