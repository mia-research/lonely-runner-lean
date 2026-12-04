# Fresh-at-C, slow-c-return continuation — v2

Rules: 1, 8, 9, 13, 15, 18, 22. This report continues the scoped actual branch in which `f` was clear at `C`, active at `D`, selected for the actual `D→E` maximum, and `c` returns at `E`. It relies on accepted `TailThirdHandoverV2`, `TailPairReturnResolutionV4`, `TailNewReaderInteractionV3`, and `TailFreshSlowReturnContinuationV7`. It does not claim closure of every fresh-at-C branch or every normalized tail.

## Paid incoming phase and local endpoint

Set `T=1/8`, `B=nextOpening(b,T)`, `C=nextOpening(c,B)`, `D=nextOpening(b,C)`, `E=nextOpening(f,D)`. The paid repeated-first-setter branch supplies an integer `K` with

`K+19/24 < cT ≤ K+7/8`, and `3c<b`.

Since `cT>0` and `cT≤K+7/8`, integer `K≥0`, so `c>19/3` and `b>19`. From `B<9/56` and the strict captured-opening gap bound `speed·gap<1/4`, we get

`C−B<3/76`, `D−C<1/76`, and `D<227/1064`.

If `c` is active at `E`, the accepted interaction result rules out `3c≤8f`, which would keep c clear; hence `8f<3c<b`. Since `f≥1`, `D>1/8`, and f is active at D, its opening label integer `N` is at least 1. Using `E=(N+1/8)/f` and `fD>N−1/8` gives

`E/D < (N+1/8)/(N−1/8) ≤ 9/7`, hence `E<(9/7)(227/1064)=2043/7448<1/3`.

Thus the saved NoFirstClear premise applies at E, where `1/8<E<1/3<7/8`, and yields an actual maximum-selected next move. f is clear at its own opening E and anchor 1 is clear in this interval, so the selected reader is not f or 1.

## Actual selector continuation

If the actual next selector at E is outside `{b,c,f,1}`, that is already an outsider handover.

If b is selected, let `F=nextOpening(b,E)`. The actual maximum at E puts c's next opening no later than F. The accepted `returned_second_excludes_first` result then makes c clear at F: otherwise it would imply `3b<c`, contradicting `3c<b`. Also `f/b<1/8`, so f's travel from its own opening E to F is less than `1/32`; f remains clear. b is clear at F by its own opening. The local bound `F<1/3+1/76=79/228<7/8` keeps anchor 1 clear. NoFirstClear therefore forces an outsider active at F, and `isMove_step` gives its actual maximum opening.

If c is selected, let `F=nextOpening(c,E)`. Since `f/c<3/8`, f's travel from its own opening E is less than `3/32`, so f is clear at F; c is clear at its own opening. Also `F<1/3+3/76=85/228<7/8`. If b is clear at F, NoFirstClear forces an outsider there. If b is active at F, the next actual selector q is b or an outsider, since c, f, and 1 are clear. An outsider resolves the branch at F. If q=b, let `G=nextOpening(b,F)`. Since c just opened at F and `c/b<1/3`, its travel to G is less than `1/12`, so c stays clear. f has advanced less than `3/32` from E to F and less than `1/32` from F to G (`f/b<1/8`), so its total travel from its opening at E is less than `1/8`; f stays clear. b is clear at G by its own opening. The endpoint satisfies `G<85/228+1/76=22/57<7/8`, so anchor 1 is clear. NoFirstClear forces an outsider active at G and its actual next maximum.

The exact weak maximum comparisons handle ties: a tied actual selector is among the cases above. The resulting local rule is: in this returned-c branch, either an outsider is selected at E; or b/c is selected and an outsider is forced at the next clear endpoint; or c is selected, b remains active, and the actual b selection forces an outsider at G. This is a finite branch application, not a uniform move budget or a global closure theorem.

## Formal status and limits

`TailFreshSlowReturnResolutionV12.lean` was checked by the root-owned isolated report-module checker with exit code 0. The main theorem is `N8Review.TailFreshSlowReturnResolutionV12.c_selected_intervene_or_resolve`; the b-selected case is `b_selected_at_E_forces_outsider`. All five `#print axioms` rows report only `propext`, `Classical.choice`, and `Quot.sound`. The module imports accepted report artifacts and the canonical checked `Fresh.Cascade` context; this is report-level Lean evidence, not an active-source theorem.

The theorem is conditional on the stated actual prefix and on c actually being active at E. The complementary `3c≤8f` condition keeps c clear at E but does not alone settle b or force the next outsider. This work does not cover all fresh-at-C branches, assert a new physical realization for arbitrary normalized tuples, or prove universal n8 closure.
