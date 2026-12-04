# Fresh f at C, c clear at E — F-return continuation

Rules scope: exact symbolic branch analysis only. No populations, samples, source edits, or compiler run.

## Incoming events

Use `C` for c's own opening, `D` for b's next opening, `E` for f's own opening, `F` for b's next opening after E. Assume the paid incoming prefix, including `3c<b`, the late-phase c condition, f active at D and its actual own opening E, b active at E with actual selector b for E→F, c clear at E, and c active at F. The last condition is a return after c's own C opening; it need not be the first such return.

Let `d=E−D`, `u=D−C`, and `v=F−E`. The exact gap facts are:

- `b d > 3/4`: b opened at D and is active again at E;
- `f d < 1/4`: f was active at D and E is its own opening;
- `c(u+d+v)>3/4`: c opened at C and is active at F, even if one or more laps intervened;
- `c u<1/12`: b's C→D opening gap is `<1/4` in b-phase and `3c<b`;
- `c v<1/12`: b's E→F opening gap is `<1/4` in b-phase and `3c<b`.

Therefore `3f<b` from the first pair, and
`c d = c(u+d+v)−c u−c v > 7/12`; together with `f d<1/4`, this gives `7f<3c<b`. This is the replacement for the unavailable `8f<3c` on this branch. `TailFreshAtEGapRatioDec3V1.lean` records the rational implication from these event-gap premises; it does not itself derive the phase premises.

## Actual selector continuation

The existing paid `late_phase_endpoint_bound` has no c-active-at-E premise. It yields `c>19/3`, `b>19`, `D<227/1064`, `E<1/3`. Thus actual b selection E→F gives `1/8<F<79/228`.

At F, b is clear at its own opening. Since `f/b<3/7`, its phase travel from E is `<3/28`, so f is clear after its E opening. The anchor is clear because F lies strictly between `1/8` and `7/8`. With c active, the complete maximum/tie split is therefore: c is selected, or an outsider is selected immediately.

If c is selected, put `G=nextOpening(c,F)`. Then `G<79/228+3/76=22/57`; c is clear at its own G opening. Since `f/c<3/7`, f travels `<3/28` from F to G and remains clear from E (total `<3/14`); the anchor is clear. The exact max split at G is b or an outsider.

If b is selected at G, put `H=nextOpening(b,G)`. Then `H<22/57+1/76=91/228<7/8`. At H, b is clear at its own opening; c has traveled `<(c/b)/4<1/12` since its G opening; f's cumulative travel since E is `<3*(3/28)=9/28<3/4`; and the anchor is clear. The paid noBand/noFirstClear fact therefore forces an actual maximum-selected outsider at H. All max ties are included by the selector splits: ties can select either listed reader or an outsider, and each listed-reader branch is followed.

## Scope boundary

The exact phase-to-gap extraction and the whole selector composition are not checked in Lean here. The V1 lemma proves only the stated affine ratio implication. The selector argument depends on applying existing actual-opening, own-opening-clearance, and noBand lemmas with the bounds above; root/reviewer should verify those interfaces. This is a candidate full discharge of the `c-clear-at-E, b-selected-E, c-active-F` branch, not a closure of the complementary c-clear-at-F branch or the entire fresh-f-at-C case.
