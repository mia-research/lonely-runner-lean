# Active-at-M/N y slice versus Claude fresh-y facet (V1)

## Exact relationship

The active-at-M/N branch here is `y ∈ InWay(M)` and `y ∈ InWay(N)`, with the actual selected move `M → N = nextOpening b M`. The paid returned-second law applied at this actual b step gives the strict bound `3b < y`. Since `b>0`, this implies `b < 3y`; in speed-ratio terms, our branch has `y/b > 3`, while Claude’s high facet only needs `y/b > 1/3`.

Therefore the **speed region** of the active-at-M/N branch is strictly contained in Claude’s high inequality facet `b < 3y`. Equality at `y=3b` is excluded by the strict return conclusion. The low face `3y≤b` is disjoint from this branch; equality `3y=b` belongs to that low face and cannot satisfy `3b<y` for positive b.

## Feature / forcing / mechanism

- **Feature:** the actual reader y is already active at M and still active at N. Claude’s fresh-y branch has y clear at M and active at N. These entry conditions are mutually exclusive, even though their speed inequalities overlap.
- **Forcing:** this branch gets `3b<y` from the returned-second law because b and y are active at both endpoints of the actual `M→N` move. Claude’s `b<3y` high-facet threshold comes from the distinct `f`-selected K, c-return at L, c-selected `L→M`, b-selected `M→N` history and its fresh-entry endpoint estimates.
- **Same or different:** both mechanisms use the same actual opening-window laws to clear the old readers at y’s next opening and then call NoFirstClear for an outsider. The speed region overlaps, but the entry feature and the forced comparison come from different actual histories. The two consumer proofs are therefore related at the P-endpoint, but they are different handover mechanisms; neither theorem may be substituted for the other without matching its prefix premises.

## Status boundary

This is exact scope reconciliation, not a new cascade theorem. `TailFreshOutsiderYActiveMNDec4V4` is the local active-at-M/N proof core and remains subject to its serial Lean check. The raw-prefix adapter `TailFreshOutsiderYActiveMNRawJoinDec4V2` is staged to connect this slice to accepted `TailKCSelectedRawPrefixJoinDec4V6`, and likewise remains uncredited until checked. Claude’s fresh-y high facet is separately checked under its stated fresh-entry history; it does not close the active-at-M/N branch by itself.
