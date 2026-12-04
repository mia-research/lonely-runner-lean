# Actual outsider selected at N: active-at-M slice (V1)

## Status and scope

This is an exact mathematical continuation record, not a Lean theorem or a full closure of the outsider-at-N branch. It covers the slice where the actual reader `y` selected at `N` was already in `InWay` at `M`, and is also in `InWay` at `N`. The complementary fresh-entry slice `¬InWay y M ∧ InWay y N` is not covered; the paid returned-second law does not apply to it.

Entry is the accepted actual `c`-selected `K → M`, `b`-selected `M → N` branch from `TailKCSelectedDec4V10.c_selected_K_forces_outsider_by_b_return` (V10 is staged for serial check and remains uncredited until that check). Its history includes the earlier actual `J → K` step and phase/opening witnesses. The output supplies `1/8 < N < 7/8`, all of `1,b,c,f,x` clear at `N`, and an actual maximum-selected reader at `N`. In this slice that selected reader is `y`, with `y` active at both `M` and `N`.

## Forced ratio and next opening

The actual `M → N` move selects `b`; since `y` is active at both endpoints, the paid `TailThirdHandover.returned_second_excludes_first` law applies with first reader `b` and second reader `y`. It gives the strict inequality

`3*b < y`.

Let `P = nextOpening y N`. Then `N < P`, `y` is clear at its own opening `P`, and the opening gap gives `y*(P-N) < 1/4`. The ratio above yields `P-N < 1/(4*y) < 1/(12*b) < 1/228`, using the inherited `19 < b`.

The accepted preceding branch’s exact endpoint derivation gives

`N < 2869/4332 + 3/28 + 1/76 = 1249/1596`.

Therefore `P < 1249/1596 + 1/228 = 314/399 < 7/8`; also `1/8 < N < P`. These are local endpoint bounds for this selected reader’s own opening, not a move-budget claim.

## Clearance of the named readers at P

The following are the actual-history phase origins and travel sums. Each sum is strictly below `3/4`, so `clear_of_window` preserves the corresponding reader’s clear status at `P`.

| Reader | Phase origin | Further travel to P | Total travel bound |
| --- | --- | --- | --- |
| `b` | `b*N = integer + 1/8` because `N = nextOpening b M` | `b*(P-N) < 1/12` from `b/y < 1/3` | `< 1/12` |
| `c` | `c*M = integer + 1/8` because `M = nextOpening c K` | `c*(N-M) < 1/12`; `c*(P-N) < 1/36` from `c/y < 1/9` | `< 1/9` |
| `f` | `f*L = integer + 1/8`, `L = nextOpening f K` | `f*(M-L) < 3/28`; `f*(N-M) < 1/28`; `f*(P-N) < 1/84` from `f/y < 1/21` | `< 13/84` |
| `x` | `x*J = integer + 1/8` from its actual opening after `H` | `x*(K-J) < 1/12`; `x*(M-K) < 3/28`; `x*(N-M) < 1/12`; `x*(P-N) < 1/36` from `x/y < 1/9` | `< 19/63` |

The phase origins and incoming travel bounds are obtained from the actual prefix `J → K → M → N`; they are not free core-clearance assumptions. In particular, `L≤M` comes from the actual `c` selection at `K`: the paid weak maximum comparison `actual_K_max_compares_active_readers` applies to `f` and `c`, both active at `K`, and allows a tie. With `f*(M-K)<3/28`, monotonicity gives `f*(M-L)≤f*(M-K)<3/28`. The ratios use `3b<y`, `3c<b`, `7f<3c`, and `3x<b`, all from the same recorded branch. For example, `c/y < 1/9`, `f/y < 1/21`, and `x/y < 1/9` follow by combining those strict inequalities with `3b<y`.

Since `P` lies in `(1/8,7/8)`, the anchor reader `1` is clear at `P`. Thus `1,b,c,f,x,y` are all clear at `P`. `NoFirstClear` now supplies an actual selected move `P → nextOpening q P`, where `q` differs from each of these six readers. This is a new-reader forcing step for this active-at-M slice; it does not classify what `q` does next.

## Feature / forcing / mechanism classification

- **Feature:** the selected outsider is active at both endpoints of the actual `b` step `M → N`.
- **Forcing:** the paid returned-second law gives `3b<y`; the actual own-opening at `P` and the history-derived phase sums clear all six named readers there.
- **Mechanism:** same return-and-clear mechanism for the speed separation, followed by a distinct fresh actual maximum at `P` outside the six-reader set.
- **Remaining:** the fresh-at-N face (`y` clear at `M`, active at `N`), and the later interaction of `q` with the remaining outsiders, are not understood here. No claim is made for the whole outsider-at-N branch or for universal n=8 closure.

## Formal status

The V10 selector module is report-only and pending root’s serial Lean check. This note records the exact scoped derivation above and must not be cited as checked formal evidence until its source premises and endpoint bounds have been independently reviewed against the accepted entry proof.
