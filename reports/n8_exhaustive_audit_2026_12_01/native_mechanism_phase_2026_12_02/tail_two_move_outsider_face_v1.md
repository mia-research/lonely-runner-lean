# Two-move outsider-face check, version 1

Rules: 1, 8, 9, 13, 15, 18, 22.

## Exact consequence of the second actual maximum

In the accepted normalized finite-set tail result, let `T=1/8`, `B=nextOpening(b,T)`, and `C=nextOpening(c,B)`, with actual `IsMove D T B` and `IsMove D B C`. Put `J=label(bT)`, `K=label(cB)`, so `bB=J+1/8` and `cC=K+1/8`.

For any `i∈D` with `InWay(i,B)`, the actual second `IsMove` gives `nextOpening(i,B)≤C`; exact next-opening identities yield the weak face

`c*(label(iB)+1/8) ≤ i*(K+1/8)`.

Equality is retained: tied active readers satisfy this face. Also, `InWay(i,B)` itself is exactly `i*(J+1/8)<b*(label(iB)+1/8)` after substituting `bB=J+1/8`; this is an endpoint identity, not an additional first-step max comparison. The physical `NativeReturnSurvivors.crossproduct_capture` theorem gives a related return characterization only for an actual arrangement/subject and its physical disparity representation; the accepted tail theorem is a finite-set result and does not silently supply that lift.

## Why this does not discharge the paid outsider guard

Under the natural `CohortPhaseRecoveryClass` placement `U=T`, `g=b`, `V=B`, `h=c`, `W=C`, its required face for `i` initially clear at `T` with positive advance from `B` to `C` is

`c*(label(iC)+1/8) ≤ i*(K+1/8)`.

Since `cC=K+1/8`, this is exactly `label(iC)+1/8≤iC`, equivalently `¬InWay(i,C)`. It is a clearance conclusion at C, not a consequence already encoded in the B-to-C maximum. If `A_i=advance(i,B,C)`, label transport gives `label(iC)=label(iB)+A_i`; the actual max face above controls only the `label(iB)` term. The target additionally needs the exact margin

`i*(K+1/8)-c*(label(iB)+1/8) ≥ c*A_i`.

When `A_i=0`, the paid face follows from the max face. When `A_i>0`, the max face alone supplies only nonnegative margin and does not supply the additional `c*A_i`; a strict max margin might discharge it, but it is not forced by the stated max comparison. If `i` is clear at B and enters at C, even the old-label max face is absent because i was not in the second step's active set. Any such i that is in Way at C falsifies the requested face exactly.

Thus the exact unconnected case is an initially clear-at-T reader with positive B-to-C advance that is still in Way at C. It can be active at B and accumulate an additional lap before C, or remain clear at B and enter after B. The first max compares only T-active readers; the second compares only B-active readers. Neither maximum by itself proves these fresh-outsider clearances. This identifies an unpaid actual application, not a failure of the two-step handovers or an isolation counterexample.

## Other paid-profile fit checks

`CohortPhaseRecoveryClass` also requires `Cohort(D,T,b)`: every reader active at T must have the same B opening. `IsMove D T B` gives only that each such opening is at most B, including strict earlier openings; it does not imply the cohort equality. `DoubleHighRecoveryClass` has prior/high advance hypotheses in addition to its outsider face; the first two handovers do not provide a preceding high move, and `TailThirdHandoverV2`'s old-b-selected-third branch has `advance(c,T,B)=1`, not the required second high advance in the direct `U=T,g=b,h=c` placement. `FastestCaptureRetention.FastestCaptureClass` requires speed dominance and individual AP-window bounds. A maximum of labelled opening times does not itself imply either speed dominance or those windows.

The already checked `TailThirdHandoverV2.normalized_tail_third_handover` does pay the old-setter split: if c was initially captured, it gives `3*b<c`, b is clear at C, and the third setter is not b; if the third setter is b, c is initially fresh and satisfies `3*c<b` plus the late-phase face. These selected-setter facts do not discharge the outsider cross-product above. The finite-set result remains distinct from the physical `IsArrangement` conclusions of the native return/canonical-return modules.

No Lean, new arrangement, physical sample, or cascade population was run. This is exact algebra/source-interface analysis; the outsider-to-paid-profile connection remains **OWED**.

## Read hashes

| Source | SHA-256 |
|---|---|
| `Fresh/NativeTwoSetterPacket.lean` | `343ded2546f6b5bdb4a879bd23400e7d4bf765f75e80584ce73195d5ecb72c8b` |
| `Fresh/NativeReturnSurvivors.lean` | `b0a6495c6f1b5b450179dd98c7f51e3bf52a3ec5453f57fd85d8aa6c6ad9e14e` |
| `Fresh/NativeCanonicalReturn.lean` | `21a8be766c68e0ed243ebcdd71a50925eff2146aada68857b75a2e3e60c65cb8` |
| `Fresh/FastestCaptureRetention.lean` | `65e4c11dfed75927cc674604903e3555d4d979e5dca560cb6726e453ff0e7dc4` |
| `Fresh/NativeCohortReturns.lean` | `2ef1db926b1c886742f93e455045cf9edeba9f82d3e2fbb6b8899a087ddff320` |
| `Fresh/NativeCohortOutsiderRelay.lean` | `a38668667fe67c31ac9206daf032afb39d91509a2909a4ee1815d28d1d31ea07` |
| `TailThirdHandoverV2.lean` | `11381f148dde5ad936d970ff148219e7ec03e8289562fc1b0ebe6544aa0cab2e` |
| `ComparableTailFirstMovesV1.lean` | `d2c6be5199109469ce285d7f77a6ea2a0eede64e2663a5172b8758fc400c7293` |
| `ComparableTailApplicationV1.lean` | `baca2e3e5b44d586b5033a98cdd67829614693ce59482bc87b8b68e06104762e` |
