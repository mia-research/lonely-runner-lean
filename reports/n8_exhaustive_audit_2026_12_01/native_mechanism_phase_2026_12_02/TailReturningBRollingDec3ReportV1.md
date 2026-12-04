Rules: 1,7,8,9,13,15,16,17,18,20,22.

# Returning b at J, continuation through K (v1)

## Scope and entry

This is a scoped continuation of the accepted `b,c,b,f,b,c,b` actual trace, after the clear-at-G outsider `x` was selected at H and the next actual selector at J was derived. It handles the branch where the actual J selector is `b`, with `K=nextOpening b J`. It does not resolve the `q≠b` branch.

The ratio premise for this branch is derived from the actual earlier `B→C→D→E→F` history by the checked `TailFreshAtEGapRatioDec3V3.actual_event_ratios`, under the saved actual-profile conditions `f` clear at C and `c` clear at E. That proof supplies `7f<3c`; the preceding actual profile supplies `3c<b`. The checked outsider entry derives `3x<b`, the actual J selector, and `1/8<H<91/228` from the normalized `E→F(b)→G(c)→H(b)→J(x)` word. No full-core-clear premise is supplied.

## Forced facts at K

Let `K=nextOpening b J`. Since b is active at J, its opening gap gives `b(K−J)<1/4`; with `b>19`, this yields `K−J<1/76`. The prior actual endpoint bounds give `1/8<J<37/57`, so `1/8<K<37/57+1/76=2869/4332<7/8`. Thus NoFirstClear forces an actual maximum-selected reader at K.

The returned-first algebra gives `x/b<1/3`. Because x is at its own opening at J, `xJ=N+1/8`; multiplying the K gap gives `x(K−J)<1/12`, hence `xK∈(N+1/8,N+5/24)`. Therefore x is clear at K. b is clear at its own opening K, and the anchor 1 is clear because K lies strictly inside `(1/8,7/8)`.

For either `s=c` or `s=f`, if s is active at J and were also active at K, the paid `returned_second_excludes_first` law applied to the actual `J→K(b)` move would force `3b<s`. This contradicts `3c<b` for c and `7f<3c<b` for f. So each c/f that was active at J is clear at K.

If s was clear at J but active at K, the helper proves its exact fresh-entry face. For a nearest integer n at K:

- c: `n−1/8−c(K−J)<cJ≤n−1/8`, with `c(K−J)<1/12`;
- f: `n−1/8−f(K−J)<fJ≤n−1/8`, with `f(K−J)<1/28`.

The lower edge is strict and the upper edge closed. This identifies the fresh return condition without assuming c or f remains clear.

At K, the actual selector is forced. If both c and f are clear at K, it differs from `1,b,x,c,f`; this is a genuinely new reader for this named set. If c or f enters on the exact fresh face, the K selector can be that reader or another active reader; the theorem preserves ties and does not assert an outsider in that case.

## Checked artifacts

- `TailReturningBRollingDec3V4.lean`: local exact fresh-face, returned-second exclusion, and x-retention helpers; isolated check exit 0, all four `#print axioms` rows standard3. Source SHA-256: `827ac2d9578d422ecc4b82bf12983606d8607b5f7c6d05e6c65275e8377d2293`.
- `TailReturningBRollingDec3EntryCoreV1.lean`: local K selector application; isolated check exit 0, standard3.
- `TailReturningBRollingDec3EntryV5.lean`, theorem `N8Review.TailReturningBRollingDec3EntryV5.actual_prefix_qb_resolves_at_K`: actual prefix adapter; isolated check exit 0, both `#print axioms` rows standard3. Source SHA-256: `feea8198c3f74c20dd0977a44b8340bdb6598e7d371b196ebe892d407fa590c5`.
- The V5 adapter derives the initial ratios from `TailFreshAtEGapRatioDec3V3`, calls `TailFreshOutsiderRollingDec3EntryV4.actual_bcf_history_b_return_forces_late_x`, and continues the same actual J witness only under its explicit `q=b` implication.

## Provenance note

EntryV3 was edited after an initial frozen checkpoint while adapting imports and unpacking; it is uncredited. EntryV4 is a preserved successor snapshot and failed compilation. EntryV5 is the checked successor. No claim relies on a reconstructed hash for the earlier V3 checkpoint.

## Remaining unknowns

The q≠b face at J remains open. In the q=b face, the c/f-clear-at-J but fresh-at-K faces are characterized exactly, but their reachability and subsequent selected-reader mechanism remain **NOT UNDERSTOOD**. No global tail closure is claimed.
