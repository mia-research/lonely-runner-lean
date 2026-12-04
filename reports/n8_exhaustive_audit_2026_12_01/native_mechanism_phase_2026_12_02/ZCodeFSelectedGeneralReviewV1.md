# ZCode general f-selected K review V1

Rules: 1, 6, 7, 8, 13, 15, 16, 18, 22.

## Frozen accepted sources

Reviewed `ZCodeTailKOneActiveDec4CoreV2.lean`, SHA-256 `f7f969d4e471eddeb46fd5a0aacb66a6183fe4eb57d86d6349a48e98084c58ef`, and `ZCodeTailKFSelectedGeneralDec4V1.lean`, SHA-256 `d773fed772d363e36d0e2531ae9bab4ca29d10ebf0e7fcd4b164a0e6fc9fe942`. Both accepted check records match those hashes, exit 0, and print their declarations with only `propext`, `Classical.choice`, and `Quot.sound`.

## Independent mathematics and FRAME review

The core arithmetic is sound: an own opening fixes phase `N+1/8`; a later return forces travel strictly greater than `3/4` lap. Strict speed ratios scale the actual opening gaps, and `clear_after_own_exit` uses strict displacement below `3/4` to retain clearance. The actual-maximum helper gives a weak `≤` comparison, so equal opening times remain valid tie cases. `step_or_lonely` offers either actual loneliness or an actual `IsMove` at any point and does not impose a first-window ceiling or move budget.

The key single-active derivation uses only `InWay f K` together with f's own opening at E and the recorded event history. It proves `15*x < 7*f`; with the prefix ratio `7*f < 3*c`, it obtains `5*x < c`. It neither assumes nor needs `InWay c K` or `¬InWay c K`. This supports the same actual `f`-selected continuation when c is absent at K, when c is active at K but clear at L, and when c is active at L. In the clear-at-L case, the branch explicitly retains the fresh-entry strip if c re-enters at N. The actual selector alternatives at L, M, N, M2, and N2 retain ties and either yield a genuine outsider or continue through the named c/b openings. Under `NoFirstClear`, loneliness at those endpoints inside `(1/8, 7/8)` is excluded, giving an actual outsider before `321/380`.

The raw producer theorem keeps its exact base prefix premises explicit: `19<b`, `19/3<c`, `3*c<b`, and `1/8<E<1/3`, together with the actual `B…H→J(x)→K(b)` opening identities, `InWay` facts, and `IsMove` witnesses. It derives `7*f<3*c` from the B/C/D/E/F history, `3*x<b` and the late-x condition from the G/H/J return history, and the H bound from the actual E/F/G/H gaps. The additional f-active-at-K return then derives `¬InWay f H`, `15*x<7*f`, and `5*x<c`; these downstream margins are not supplied as profile assumptions. The output preserves the same actual q/K/r witnesses and only applies the f-selected continuation when the actual K selector is `r=f`.

## Scope and outstanding connection

This is a native conditional branch result and an actual-prefix producer join. It resolves the f-selected K branch to an outsider within the named set complement `{1,b,c,f,x}`; it does not itself prove the later outsider's interaction or recovery to isolation. It also does not resolve q≠b at J, b-clear-at-J, the c-only-selected branch, or the physical arrangement/subject/rescaling join. The separate Beyond-W1 A1/A2/A3 lemmas remain endpoint analyses pending a composition that carries their actual producer `IsMove` witnesses; no integration credit is claimed for them here.
