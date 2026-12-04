# Fresh-at-C, slow-c-return continuation — v1

Rules: 1, 8, 9, 13, 15, 18, 22. This report continues only the accepted repeated-first-setter branch in which `f` is clear at `C`, active at `D`, selected for the actual `D→E` maximum, and `c` returns at `E`. It uses the accepted `TailThirdHandoverV2`, `TailPairReturnResolutionV4`, and `TailNewReaderInteractionV3` results. It does not claim closure of every fresh-at-C branch.

## Local endpoint from the paid late phase

Write `T=1/8`, `B=nextOpening(b,T)`, `C=nextOpening(c,B)`, `D=nextOpening(b,C)`, `E=nextOpening(f,D)`. In this repeated-b branch the paid tail theorem supplies an integer `K` with

`K+19/24 < cT ≤ K+7/8`,

and `3c<b`. Since `cT>0` and `cT≤K+7/8`, integer `K≥0`. Therefore `c>19/3` and `b>19`.

The accepted first endpoint has `B<9/56`; each captured opening gap is strictly less than `1/(4·speed)`. Hence

`C−B < 3/76`, `D−C < 1/76`, and `D<227/1064`.

Now assume `c` is active at `E`. The accepted interaction theorem says that `3c≤8f` would keep c clear at E, so activity forces `8f<3c<b`. In particular `f≥1` and `D>1/8`; with f active at D, its label integer `N` is at least 1. Since `E=(N+1/8)/f` and `fD>N−1/8`,

`E/D < (N+1/8)/(N−1/8) ≤ 9/7`,

so `E < (9/7)(227/1064)=2043/7448<1/3`. This uses the actual opening of f and the narrow old c phase; it is much stronger than the coarse bound from `f≥1` alone.

The saved noBand premise now applies at E: `1/8<E<1/3<7/8`. It forces a non-clear reader and therefore an actual maximum-selected next handover `E→F`. Since f is exactly clear at its opening E and the unit anchor is clear throughout this interval, the selected reader is not f or 1. The available reader is c (by this branch), b if it returned, or an outsider.

## Intervene-or-resolve continuation

If the selected reader at E is outside `{b,c,f,1}`, the outsider handover is already obtained.

If b is selected, put `F=nextOpening(b,E)`. The actual max at E gives `nextOpening(c,E)≤F`; because `c≤3b`, the paid `NativeComparableFastPair.other_clear_at_max` makes c clear at F. Also `8f<3c<b`, so `f/b<1/8`; f starts at its own opening E and moves less than `1/32` by F, hence remains clear. b is clear at F by its own opening, and `F<1/3+1/76=79/228<7/8`, so the anchor is clear. NoBand forces an outsider active at F and `isMove_step` supplies its actual maximum opening.

If c is selected, put `F=nextOpening(c,E)`. Since `f/c<3/8`, f moves less than `3/32` from its exact opening at E, so f remains clear; c is clear at its own opening. Also `F<1/3+3/76=85/228<7/8`. If b is clear at F, noBand forces an outsider there. If b is active at F, the next actual selected reader is either b or an outsider (c,f,1 are clear). An outsider resolves the branch immediately. If b is selected, put `G=nextOpening(b,F)`. Now c starts at its own opening F and `c/b<1/3`, so it advances by less than `1/12` at G and remains clear. From E through F, f advances by less than `3/32`; from F through G, `f/b<1/8` adds less than `1/32`, for total less than `1/8` from f's opening at E, so f remains clear. b and the anchor are clear at G, and `G<85/228+1/76=22/57<7/8`; noBand forces an outsider active at G and the actual next maximum.

Thus, in this specific slow-c-return branch, exact prior phase, speed ratios, and the real maximum choices produce an outsider setter by E, F, or G, with no supplied `hcore`. This is a bounded local branch argument, not a global cascade budget or isolation theorem.

## Remaining boundaries

The report only covers c active at E after f was fresh at C. The sufficient condition `3c≤8f` instead keeps c clear at E; it does not by itself settle b's status or force an outsider-profile premise. Exact equality is included in the clear branch. The opposite inequality `8f<3c` is necessary for c's return but alone does not assert that c returns. The Lean draft `TailFreshSlowReturnContinuationV2.lean` stages the late-phase endpoint and actual-next lemma; it is uncompiled and its acceptance remains pending root review.
