# Independent review: H1 active-y-at-M/N raw-prefix continuation

Rules: 1, 6, 7, 8, 13, 15, 16, 18, 22.

## Frozen checked chain

- `TailFreshOutsiderYActiveMNDec4V6.lean`, SHA-256 `95ed55bc4be59acedbb7508f3d0c7859c7bd59ac267b4e2475fd9d13aafd3297`: exit 0, six printed declarations, all with only `propext`, `Classical.choice`, and `Quot.sound`.
- `TailFreshOutsiderYActiveMNAdapterDec4V6.lean`, SHA-256 `ae81b3ba1183a533e568aee8254adc15bc30e363eeb79958beffe670b68cd7d2`: exit 0, three printed declarations, same standard three axioms.
- `TailFreshOutsiderYActiveMNRawJoinDec4V7.lean`, SHA-256 `95fcc5829f29e06eead8ab43911da296a6a12a30576742328261c045dbb55efc`: exit 0, three printed declarations, same standard three axioms; accepted output SHA-256 `0e95b2c814940c6acdfcb8400baa8f789c63d080c51177a8e03aee1f68a829df`.

The checked dependency chain records RawPrefixJoinV6 at SHA-256 `770a359be7e96f7a80a7972cc535488dda3d690cf0c87f6da6b99d5e6505543c` and TailKCSelectedDec4V10 at `886a153cb7eb73a6ea15e9774839ff8c0d593cd1cf85d7cb8e8eaf56fe75e0fd`. The predecessors AdapterV5 and RawJoinV6 are not credited here; the reviewed adapters are V6 and RawJoinV7.

## Core math and selector handling

The core result is explicitly the H1 slice where y is active at both M and N, with the actual move M→N selecting b and actual N→P selecting y (CoreV6 lines 80–88). It invokes the paid returned-second law with these actual move and phase facts (lines 101–104), deriving `3*b<y`; this inequality is not a raw-prefix assumption. This is an H1-specific implication and must not be imported into Claude’s separate f-selected-K/c-recapture branch.

The exact time chain preserves the endpoint bounds: M is bounded using K→M and `c>7/3`; N is bounded by `1249/1596`; then `P<314/399<7/8` follows from `3*b<y`, `b>19`, and y’s actual opening (CoreV6 lines 113–151). This is the strict interior needed for `NoFirstClear` to force an actual selector at P. The resulting calculation clears the named readers 1,b,c,f,x,y there (lines 152–287); the output packages an actual q step with q unequal to all six (the theorem statement at lines 84–88). Closed-window clearance arguments are used for the equality faces; the forced-step interval itself is strict.

AdapterV6 preserves the two V10 M/N outcomes (lines 18–28, 56–67). The early-M selector is already outside `{1,b,c,f,x}`. In the later branch, an actual b-selected M→N move leaves those readers clear and an actual selector z at N. If z≠y, z is already outside the named five; if z=y, the adapter supplies y’s active-at-M fact and calls the core, which supplies the six-clear P point and actual outsider step (lines 68–84). No c-at-K branch is claimed unless it is the actual witness carried by the V10 outcome.

RawJoinV7 composes the accepted raw B…J prefix and raw K continuation (lines 93–106). It retains the actual J selector q and the maximum comparison `nextOpening b J ≤ nextOpening q J`, so ties are not erased. Only the q=b continuation is postprocessed; within it, the selected K reader r remains existential and the adapter is applied only on r=c, with `hyM` explicitly supplied (lines 98–114). This review therefore credits the exact q=b, r=c, y-active-at-M subbranch and the early-M / z≠y exits described above, not other q/r cases.

## Scope limits

The retained base facts include the raw prefix, its actual move witnesses, positive lower-bound data, `b>19`, `3c<b`, the recorded H window, active c/f at K, and the V10 continuation outcomes. The proof does not resolve q≠b or r≠c beyond their retained actual witness data; it excludes the y-clear-at-M fresh-entry slice; it does not continue the new P outsider through all subsequent choices. This is a local actual-cascade branch result, not whole-tail or global closure, and it does not supply physical membership or a universal arrangement join.

The source files and theorem chain were checked as specified above. Earlier failed/uncompiled source versions remain uncredited and unchanged.
