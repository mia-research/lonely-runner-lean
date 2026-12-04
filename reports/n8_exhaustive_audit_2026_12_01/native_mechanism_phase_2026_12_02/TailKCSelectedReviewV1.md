# TailKC selected-K review V1

Rules: 1, 8, 13, 16, 18, 22.

## Frozen source and check

Reviewed `TailKCSelectedDec4V10.lean`, source SHA-256 `886a153cb7eb73a6ea15e9774839ff8c0d593cd1cf85d7cb8e8eaf56fe75e0fd`. Its check record reports exit 0, matching source hash, and five declarations with only `propext`, `Classical.choice`, and `Quot.sound`. The accepted helper `TailKFreshReaderRollingDec3V8.lean` has SHA-256 `f70ee853365ca306d259e3bb34794f2d299cffa9e618d215800791ded44ef039`; its four declarations also have only the standard three axioms. The records preserve canonical dependency hashes and unchanged canonical manifest.

## Independent mathematics and FRAME review

The theorem is conditional on the recorded actual prefix ending at `J→K` with b selected, both c and f active at K, and the actual K move selecting c. It additionally requires the exact history ratios `3c<b`, `7f<3c`, `7x<3c`, `3x<b` and `1/8<H<91/228`; the raw-prefix producer join for those hypotheses is separate.

The accepted V8 helper gives the actual K→M c-opening continuation and its active-only selector at M. If the selected reader q is not b, all five named readers `{1,b,c,f,x}` are clear at M and q is a genuine outsider. If q=b, `M→N=nextOpening b M` is the actual move. The strict local gaps yield `N<7/8`; c, f, x and anchor 1 are clear there, while b is clear at its own opening. Since NoFirstClear excludes loneliness at this N, an actual maximum-selected reader exists and is outside the five named readers.

The phase and travel details are coherent: `3c<b` gives `c(N−M)<1/12`; `7f<3c` gives `f/b<1/7`; `7x<3c` and `3x<b` give the stated x travel bounds. For f, `L=nextOpening f K≤M` follows from the actual c-selected K maximum with both c and f active, retaining equality for ties; this justifies using f's own-opening phase at L to clear it at N. All clearance uses are strict travel inside the closed `1/8`-to-`7/8` clear strips.

This proves only the actual c-selected K continuation under its supplied prefix and ratios. It does not prove the raw B…J producer, the alternative actual selector at K, later outsider interactions, a universal tail theorem, or the physical n=8 assembly. Branch reachability is not required for using this as one conditional case of an exhaustive consumer split; reachability remains a separate mechanism question.
