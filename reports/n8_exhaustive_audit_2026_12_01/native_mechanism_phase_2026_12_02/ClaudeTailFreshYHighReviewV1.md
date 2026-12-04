# Independent review: fresh-y high facet V2

Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

## Checked sources

- `ClaudeTailFreshYDec4CoreV2.lean`, SHA-256 `e5001b6998b09d4b898760ec52ae4f45195195a05bd38b0d9f094dafba961940`; accepted check is exit 0 with 13 declaration rows, all using only `propext`, `Classical.choice`, `Quot.sound`.
- `ClaudeTailFreshYDec4JoinV2.lean`, SHA-256 `caae6c93dd7361a9c25ca8e3d777cb2997822dc1fc561eaa339747abf7f3207d`; accepted check is exit 0 with the public raw-prefix join using only the standard three axioms.
- RootFixV2 records the restricted-`linarith` repair adding existing `0 < f`; it adds no mathematical premise. V1 files and failed check remain uncredited.

## Math and actual-history scope

The core’s bound chain is exact: `K < 151/228`, `L-K < 7/60`, `M-L < 7/180`, `N-M < 1/76`, and on `b < 3y`, `P-N < 3/76`. Thus `N < 1421/1710`, `P < 2977/3420 < 7/8`, and `P > 1/8`. The earlier draft’s `3/76` bound for `M-L` is not used by V2. Old-reader clearance uses the saved own-opening phases at J, L, M, and N plus the named travel estimates; the anchor is clear on the resulting open interval. The max argument retains ties and concludes lonely-at-P or an actual next selector outside `{1,b,c,f,x,y}`. The join’s chosen `NoFirstClear` premise removes the lonely alternative only because P is strictly inside `(1/8,7/8)`.

The actual raw-prefix inputs derive the needed `7f < 3c`, `15x < 7f`, `3x < b`, and H-window bounds through the checked history helpers; these are derived margins, not additional assumed profile conditions. The face is `b < 3y`; the subface `y ≥ b` is a corollary, while the complementary `3y ≤ b` low face is separate work.

For exact cascade-history attribution, the join records the actual moves through K→L and resumes with the actual y move N→P, but it does not assume `IsMove ds L M` or `IsMove ds M N`; it only assumes the corresponding opening identities and active-reader conditions. The endpoint theorem is valid at that weaker scope. A caller crediting the full selected word must carry those two paid move facts alongside its use. This is an actual-history composition detail, not a defect in the endpoint clearance proof.

## Scope

This is a conditional local branch result under its explicit raw-prefix facts and the chosen `NoFirstClear` tail state. It does not establish branch reachability, continue the outsider after P, prove the low face, or close the whole tail or n=8 problem. No clock, move budget, window floor, or imported density/coverage argument is used.
