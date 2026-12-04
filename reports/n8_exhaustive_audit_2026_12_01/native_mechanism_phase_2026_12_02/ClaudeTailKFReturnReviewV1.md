# Claude f-selected K / c-active L review V1

Rules: 1, 8, 13, 16, 18, 22.

## Frozen sources and checks

- `ClaudeTailKFReturnDec4CoreV2.lean`, SHA-256 `64728c74f40bec66a8e122d72f1a26313100e35316cad37cdb71d41d409fdfcf`; check exit 0, output SHA-256 `b5f13a3eaff63d4b3147aabd91182501f32fa8b88acd70e2368cef0a7e653d25`. All 11 printed declarations have only `propext`, `Classical.choice`, `Quot.sound`.
- `ClaudeTailKFReturnDec4JoinV2.lean`, SHA-256 `842af00789dcf8442dd807d2c2bf3a6ab0d21d43e6ed092fad39f21dc48a8703`; check exit 0, output SHA-256 `ae4c10c8f687d83b623863ddfc55e6a238f1a9509585df99bf3c134497aeabf1`. All 5 printed declarations have only the same standard three axioms.
- Both check records report unchanged canonical manifest and preserve the pinned external compiler/package trust boundary.

## Independent mathematics and scope review

The checked conditional branch starts with the actual B…J prefix, actual `J→K` selection by b, both c and f active at K, actual K maximum selecting f, and c active at `L=nextOpening f K`. The paid returned-second result is applied with its required activity at both endpoints and yields the strict `3f<c` plus f-clearance at `M=nextOpening c L`.

At L, c's activity supplies an actual move without using the tail state. The active-only selector cases are exhaustive: q is an outsider, b, or c, since f, x, and 1 are proved clear. The weak maximum comparison is retained, so ties are covered. For q=b, c-clearance at N follows by contradiction from the same paid returned-second law: c active at N would force `3b<c`, incompatible with `3c<b`. For q=c, L→M is the actual move; the prior K-step law clears f at M, and the travel bounds clear x and 1. At M only b or an outsider can be selected; if b is selected, the proved N clearances leave only a lonely outcome or an actual outsider.

The helper lemmas preserve strict travel bounds and clear-window endpoints: positive elapsed gaps plus travel below `3/4` from an own-opening phase place the endpoint in a closed clear strip. The join derives the speed ratios and H-window from the raw prefix; `NoFirstClear` is used only to exclude the explicitly returned lonely alternatives in the join, not to create the L selector.

This is an exhaustive conditional case theorem; it does not require a separate witness proving this branch reachable in order to use it as one case of a later exhaustive consumer split. Reachability remains unproved and is a separate mechanism-understanding question. Scope is not the entire K selector, the c-clear-at-L face, the exactly-one-active K cases, q≠b at J, or the full tail/global n=8 result. The accompanying ReportV2 still labels itself DRAFT and says compile is pending; that status text is stale relative to these source-bound check records. Common-import/integration verification remains separate.
