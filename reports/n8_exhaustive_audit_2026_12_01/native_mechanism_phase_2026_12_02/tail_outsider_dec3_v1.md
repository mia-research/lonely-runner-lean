# Outsider continuation, Dec. 3 (v1)

## Scope

This note continues only the accepted fresh-`f`-at-`C`, `c`-clear-at-`E` branch after the actual `b,c,b,f,b,c,b` handovers. The accepted `TailFreshClearJoinDec3V4.normalized_fresh_clear_branch` reaches an outsider `x` at `H`, where `b,c,f,1` are clear. The separate `c`-return-at-`E` continuation and the `c`-clear-at-`E` selector tree are prior accepted work and are not reopened here.

The new branch is `x` active already at `G` and still active at `H`. “Active at `G`” is the exact premise used; it does not mean `x` was first encountered there, or that it stayed active at every intervening instant.

## Forced continuation in this branch

At `G`, `b` and `x` are both in the way. The actual move `G → H` selects `b`, and `x` is still in the way at `H`. The accepted `returned_second_excludes_first` law applies to this actual pair return. It yields

* `3b < x`; and
* `b` clear at `J = nextOpening(x,H)`.

The accepted H-branch has `7f < 3c < b`, `c`'s own opening at `G`, `f`'s own opening at `E`, `c(H−G) < 1/12`, and `f(H−E) < 5/14`. From `3b < x` and the speed chain,

* `c/x < 1/9` and `f/x < 1/21`;
* the opening gap gives `x(J−H) < 1/4`, hence `c(J−H) < 1/36` and `f(J−H) < 1/84`.

Therefore `c(J−G) < 1/9 < 3/4`, and `f(J−E) < 31/84 < 3/4`. Their own-opening phases show they remain clear at `J`. Since `x ≥ 1` and `H < 91/228`, `J < 91/228+1/4 = 37/57 < 7/8`; also `J > 1/8`. Thus anchor `1` is clear at `J` too.

At `J`, `b,c,f,x,1` are all clear. The saved `NoFirstClear` premise forces an actual maximum-selected reader `y` at `J`; it is distinct from all five. This is a second distinct outsider handover, with ties handled by the actual `IsMove` maximum relation. The exact theorem draft is `TailOutsiderDec3V1.active_at_G_forces_second_outsider`.

## Source and proof status

The pair-return implication is reused from accepted `TailThirdHandoverV2.lean`, theorem `N8Review.TailThirdHandover.returned_second_excludes_first`. The first outsider and b,c,b,f,b,c,b endpoint facts are in accepted `TailFreshClearEntryDec3V2`, `TailFreshClearAtESelectorDec3V4`, and `TailFreshClearJoinDec3V4` artifacts. The rational estimates above are the derivation connecting those facts to a new handover.

`TailOutsiderDec3V1.lean` is a report-only Lean draft. It has not been compiled or axiom-checked; root owns the serial isolated compiler check. Treat the formal status as pending until that check passes.

## Remaining unknown slice

This result does not cover an H-outsider `x` that is clear at `G`. That complement includes readers active earlier at `E` or `F` but clear by `G`, and readers clear at each sampled point `E,F,G` but active at `H`. Actual max selection supplies weak opening comparisons for any reader active at a preceding sampled point (ties included), but the current paid pair-return hypothesis requires simultaneous activity at the earlier point and the selected point. No applicable paid rebound or recovery profile has yet been shown for the clear-at-`G` face. That face remains open; this note makes no claim of universal outsider continuation or cascade closure.

More precisely, the accepted prefix has actual moves `E → F` selected by `b`, `F → G` selected by `c`, and `G → H` selected by `b`. Thus for this same outsider `x`, activity at `E` entails `nextOpening(x,E) ≤ F`; activity at `F` entails `nextOpening(x,F) ≤ G`; and activity at `G` entails `nextOpening(x,G) ≤ H`. These are weak comparisons, so equal-opening ties are included. Only the last comparison together with activity at `H` matches the paid `returned_second_excludes_first` mechanism used above. Earlier activity followed by clearance at `G` does not imply the required simultaneous return premise, and the opening comparison alone supplies no replacement profile.
