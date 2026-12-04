Rules: 1, 6, 7, 8, 13, 15, 16, 18, 22.

# Fresh y clear at M, active and selected at N

## Exact branch

The word is the accepted raw-prefix branch with the same actual selectors `q=b` at J and `r=c` at K, with both c and f active at K. Its next recorded moves are `K→M=nextOpening(c,K)`, selected by c, and `M→N=nextOpening(b,M)`, selected by b. The incoming fresh reader y is clear at M, active at N, and the actual selected reader on `N→P=nextOpening(y,N)`. This entry condition differs from the already treated y-active-at-M/N case and from Claude's f-selected-K/c-return-L word. The endpoint theorem requires the actual `IsMove` facts for K→M, M→N, and N→P; it preserves maximum ties.

## High-facet calculation

Partition the speed comparison at the final selected move into `b<3y` and `3y≤b`; equality belongs to the latter. On the high facet, no return law is used for y: because y was clear at M, the paid returned-second comparison does not apply. The accepted raw-prefix profile supplies `19<b`, `3c<b`, `7f<3c`, `7x<3c`, `3x<b`, and the H window. Exact opening gaps and the weak K maximum comparison give:

- `c(M−K)<1/4` and `c>7/3`, hence `M−K<3/28`;
- `b(N−M)<1/4` and `b>19`, hence `N−M<1/76`;
- `N<1249/1596`;
- `y(P−N)<1/4` and `y>b/3>19/3`, hence `P−N<3/76` and `P<328/399<7/8`; also `P>1/8`.

At K, c is the actual maximum-selected reader while f is active. The paid maximum comparison therefore gives `L=nextOpening(f,K)≤M`, including ties. Thus f's own opening phase at L is valid through P. The derived phase travels to P are:

- b from its own opening at N: `b(P−N)<3/4`;
- c from its own opening at M: `c(P−M)<1/12+1/4=1/3`;
- f from L: `f(P−L)<3/28+1/28+3/28=1/4`;
- x from its own opening at J: `x(P−J)<1/12+3/28+1/12+1/4=11/21<3/4`.

Each is strict, so the phase clear windows apply. y clears at its own P opening and the anchor clears because `1/8<P<7/8`. `NoFirstClear` then supplies an actual P selector outside `{1,b,c,f,x,y}`. The new report-only Lean draft `TailFreshOutsiderYClearMActiveNDec4V2.lean` encodes this conditional endpoint step.

## Boundary and mechanism status

The low face `3y≤b`, including equality, is not discharged for this c-selected-K word. Claude's low/high endpoint theorems have a different incoming selected word (`K→L(f)→M(c)→N(b)`), so their endpoint conclusions cannot be substituted without proving a matching actual prefix. The feature here is fresh entry at M followed by activity/selection at N; the forcing on the high facet is accumulated opening-phase clearance, not a return inequality. The mechanism shares the ordinary next-opening clearance law and NoFirstClear terminal step with the active-y branch, but has a different entry and speed split. Until the raw consumer is checked, this remains a scoped conditional mechanism result, not coverage of the whole c-selected-K branch or a universal n=8 closure.
