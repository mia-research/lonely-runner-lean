# Independent review: Claude fresh-y recapture

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

## Scope reviewed

I reviewed `ClaudeTailFreshYRecaptureDec4CoreV2.lean` (SHA-256 `e199f49353841004a30ac733213d672765ffa40af9d651628a0a56988a270c07`) and its recorded check (`exit_code: 0`, output SHA-256 `3e16a72a36d341c902ebe04ff658240924ad64d66c00e1da5585056952ce8f65`). The printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The predecessor V1 is uncredited; V2 is the source reviewed here.

The raw-prefix candidate `ClaudeTailFreshYRecaptureDec4JoinV2.lean` has SHA-256 `084c37b41638fba5714756d4555c5272b192865b2c973876ae1768bf4edc59c0`; at review time it has no check record. I do not credit that join as compiled or accepted.

## Mathematical review

The c-recapture calculation is sound under its explicit hypotheses. From c's phase at M and re-entry at P, `c*(P−M)>3/4`. The recorded b step gives `c*(N−M)<1/12`; the y opening gives `y*(P−N)<1/4`. Subtracting the first short segment yields `c*(P−N)>2/3`, while the y-step upper bound implies `c*(P−N)<(c/y)/4`; hence `8*y<3*c`. This is a derived local consequence, not a supplied profile margin.

The named-time estimates are also consistent: `N<2869/4332+7/60+7/180+1/76`, and `P−N<1/(12*b)<1/228` using `b>19`, so `P<314/399<7/8`. At R, c is at its own opening; y travels less than `3/32` from its phase at P and is clear. Readers f and x already active at P are cleared by the actual maximum-retention lemma; if clear at P and active at R, their exact fresh-entry strips are retained. The anchor case is handled without assuming a uniform time bound: it is clear at P, and a fresh anchor entry at R requires `P≤7/8<R`. The R result remains a lonely instant at/after 7/8 or an actual selected outsider with the stated active-at-P comparison. The separate b-selected R→Q theorem uses the actual b move and preserves the corresponding clearances and next-selector dichotomy.

## Actual-history join issue

The core theorem `c_recapture_selected_step` and the raw-prefix candidate both take `hwyN` and `hP : P=nextOpening y N`, but neither supplies `hmNP : IsMove ds N P`. Thus the checked core proves a conditional opening-time lemma, while the advertised raw actual-history branch has not yet connected y's opening at P to the actual selector at N. This does not invalidate the recapture arithmetic, but it prevents crediting the result as the stated actual cascade continuation until an immutable successor carries that move (or the report is narrowed to a counterfactual opening statement). The actual c selection at P is correctly explicit as `hmP`.

## Frame and limits

The result is confined to the actual f-at-K, c-at-L, b-at-M/N history and the conditional c-in-way-and-selected-at-P branch. It does not assume y was active at M, does not force c's selection at P from the necessary ratio alone, and does not close the fresh f/x strips or other active maxima. No physical membership or universal tail claim follows. This is a native local recapture calculation, with the actual selector join still outstanding.
