Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Parent 50: actual X-to-B/T branch

**Scope:** zero-based saved parent ordinal 50, tuple `(2,3,4,6,7,25)`, and its eight existing open residual cells only. No new population or cascade run. The exact row transcription and input hashes are in `Root50BSelectorDec4V1.json`. `[PROVISIONAL: covering]` applies only to source-row/open-cell geometry.

## Exact branch found

Use scaled `R=8t` consistently. On the branch where x3 is active at named opening `A=9/g4`, the actual A move is `A→X=9/g3`. At X, x1, x3, x4 are clear. The remaining candidate phases are:

- x2 active iff `7g3 < 9g2 < 9g3`, with opening `B=9/g2`;
- x5 active iff `15g3 < 9g5 < 17g3`, with opening `T=17/g5`;
- x6 active iff `47g3 < 9g6 < 49g3`, with opening `Y=49/g6`.

The parent bounds give `Y < B` and `Y < T`. Consequently, if x2 is active, the actual X selector is B when x5 is clear, or `max(B,T)` when x5 is active. The tie face is exactly `9g5=17g2`; it is retained. If x2 is clear, T outruns Y when x5 is active; if both x2 and x5 are clear, an active x6 selects Y. Closed phase boundaries are clear.

At B itself, x0, x2, x3 are clear over the full closed parent. The actual B step is therefore fixed or set by x1, x4, x5, or x6, including simultaneous blockers and tied maxima. The exact candidate windows and later move comparisons are **NOT UNDERSTOOD**; no terminal or cascade-fix claim is made for this branch.

## Paid comparison and limits

The exact X phase/selector pattern from `Root2NativeSeedRouteDec4V8` is reused for x1/x3/x4 and x5/x6 arithmetic. Its whole consumer and `Root2NativeSeedRouteDec4V24` do not apply to parent 50: those require `g2≤3`, while the saved open cells here have `g2>3`. The Root1/SlowCore domains also do not contain parent 50 because they require `g4≤6`. This is a concrete neighboring-domain branch, not evidence of a new arrangement type or isolation failure.

Lean draft `Root50BSelectorDec4V1.lean` proves a source-bounded actual-step result at B: B is fixed or its actual setter is among x1/x4/x5/x6. It is uncompiled and needs root review. No physical membership or start-to-A reachability is claimed.
