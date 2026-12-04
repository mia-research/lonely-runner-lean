# Independent review: fresh-y low face V2

Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

## Checked sources

- `ClaudeTailFreshYLowDec4CoreV2.lean`, SHA-256 `9288e8089dcb6859bb859f5cfc8d4219f78f1db78ba8fc5b12ad33ba762c32de`; accepted check exit 0 with 19 declaration rows, all using only `propext`, `Classical.choice`, and `Quot.sound`.
- `ClaudeTailFreshYLowDec4JoinV2.lean`, SHA-256 `02b91f160a5a59723f6943a44096349c609352c320213d28d2b1030fe0d83642`; accepted check exit 0 with both raw-prefix join declarations using only the standard three axioms.
- RootFixV2 records the compiler repair: the restricted arithmetic step needed the already available `0 < f`; no mathematical hypothesis was added. V1 remains uncredited.

## Math review

The entry calculation is exact. On `3y ≤ b`, the b-opening step gives `y(N−M)<1/12`. Since y is clear at M and active at N, its phase at N lies strictly in `(n−1/8,n−1/24)`, so its own opening P satisfies `1/6 < y(P−N) < 1/4`. Thus `b(P−N)>1/2`; if b is recaptured at P, the saved b-own-opening phase forces `3/4 < b(P−N)`. The anchor implication is correctly limited to `InWay 1 P → 7/8<P`.

The recapture thresholds follow from the same own-opening and travel inequalities: b requires `3y<b`; c requires `8y<3c`; f requires `53y<21f`; x requires `77y<45x`; and the anchor requires `301y<1710`. On `3c≤8y`, c, f, x, and y are clear at P. On the stricter mid face `c≤y`, the source proves `P<595/684<7/8`; if b is the selected reader there, its next opening Q is below `151/171`, with b, c, f, x, and y clear. Because `151/171>7/8`, the theorem retains a lonely-at-or-after-7/8 alternative and only excludes an anchor selector when Q≤7/8. Ties are retained through `IsMove` and the max-step split.

The raw joins derive the prefix ratios from the accepted history helpers. They use `NoFirstClear` only to eliminate lonely instants strictly inside `(1/8,7/8)`; they preserve a lonely alternative at or after 7/8. The weak endpoint assumptions do not include `IsMove ds L M` or `IsMove ds M N`: the opening identities and active-reader conditions are present, but those two selector facts must be carried alongside if a caller credits this as the complete chosen cascade word. This is an actual-history composition detail, not a defect in the endpoint statements.

## Scope

The whole `3y≤b` theorem gives the exact entry strip and state at P, not a complete continuation. The `c≤y` mid face is advanced through a b-selected Q alternative; the slow `8y<3c` face and the continuation after Q on `3c≤8y<8c` remain open. Lonely/anchor/outsider alternatives are kept where the hypotheses permit them. No new point, speed vector, time floor, global budget, or universal closure is claimed.
