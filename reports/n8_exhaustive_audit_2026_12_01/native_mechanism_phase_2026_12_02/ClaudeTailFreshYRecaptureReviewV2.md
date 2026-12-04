# Independent review: Claude fresh-y recapture, checked join

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

## Checked artifacts

- `ClaudeTailFreshYRecaptureDec4CoreV2.lean`, SHA-256 `e199f49353841004a30ac733213d672765ffa40af9d651628a0a56988a270c07`: accepted, exit 0, 19 printed declarations; all list only `propext`, `Classical.choice`, and `Quot.sound`.
- `ClaudeTailFreshYRecaptureDec4JoinV3.lean`, SHA-256 `3022e20b853892751bfd405baec081d0e71c4e3696c390775379b96323d0dcb9`: accepted, exit 0, one printed theorem; standard three axioms only. Its accepted output SHA-256 is `4fccba7f0f1f5bd0d8941dcc4edda690e1cf2cdd73d961412b4623f85c197620`.

V1/V2 join drafts remain historical; this review binds to JoinV3. The earlier V1 review remains preserved and is superseded for the corrected join scope by this file.

## Mathematical and history review

The selected c-at-P calculation is valid under the recorded phase and move hypotheses. From c's own phase at M and re-entry at P, `c(P−M)>3/4`. The prior b handover gives `c(N−M)<1/12`, and y's actual N→P step gives `y(P−N)<1/4`. Therefore `c(P−N)>2/3`, while the y-step upper bound gives `c(P−N)<(c/y)/4`; hence `8y<3c` is derived rather than assumed.

The local time bounds preserve the anchor boundary correctly. The earlier chain yields `N<2869/4332+7/60+7/180+1/76`; `b>19` and `3b<y` yield `P−N<1/(12b)<1/228`, so `P<314/399<7/8`. At R, c is at its own opening. y travels less than `3/32` from its phase at P and is clear. Readers f and x active at P are cleared by the actual c-selected maximum-retention lemma; clear-at-P entrants retain the exact fresh strips in the theorem. The anchor is clear at P. A fresh anchor at R is possible only across the boundary `P≤7/8<R`; it is not silently discarded. The lonely alternative at R is retained only when `R≥7/8`, so `NoFirstClear` is used strictly within its open normalized interval.

JoinV3 now carries the previously omitted actual moves L→M, M→N, and N→P as explicit hypotheses and returns those same witnesses. It also carries the earlier actual moves through K→L and the actual c-selected P→R step. The join does not infer these selections from opening-time identities; it proves the recapture result conditional on this fully specified branch of the actual word. This distinction is essential and correctly reflected in V3.

## Scope

This is one conditional branch: the raw prefix reaches f-at-K, c-at-L, b-at-M/N, y-active-at-N and selected N→P, then c is in way and selected at P. The result gives the exact recapture data and the next actual selector classification; if b is selected at R, `c_then_b_step` supplies a further conditional actual move and clearance result. It does not force c's selection at P from the necessary ratio alone, close the fresh f/x entry strips or all outsider branches, or prove a universal tail result. The anchor continuation beyond 7/8 remains the neighboring ZCode route. No physical membership or whole-n8 claim follows.
