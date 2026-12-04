# Independent review: fresh f after the c recapture

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

## Checked chain

- `ClaudeTailFreshFAfterCDec4CoreV1.lean`, SHA-256 `af51fbc0057aa32a515e859f5c74b67d12b875d2ef81bfb1cbb30c23a39e0547`: exit 0, 11 printed declarations, standard three axioms only; accepted output hash `99120a23abad8fd8f8902ac5ac34f18d308fb5ce3846d0b071f6116c489ba7a9`.
- `ClaudeTailFreshFAfterCDec4JoinV1.lean`, SHA-256 `49b79958c75eaeb74ae4a78d0584b23e64afb6ce5b34871f3654f4e0658c80d1`: exit 0, one printed theorem, standard three axioms only; accepted output hash `17147a7aeec48aca14f6d3540f7c4f1ff936826d3e1082a320d0f4eaa707019f`.

## Exact local derivation

The word is specifically the Claude f-selected-K prefix through c's actual P→R recapture and the branch where f is clear at P, active at R, and actually selected R→S. The supplied L→M, M→N, and N→P moves are explicit hypotheses of the raw join and are returned unchanged; the theorem does not infer them from opening identities. P→R and R→S are also explicit actual moves.

From f's own phase at L, its fresh-entry strip at P/R, and `f(P−L)>0`, the integer label advances by at least one. This yields `3/4<f(R−L)`. The earlier word bounds give `f(N−L)<1/12+1/28` and c's selected opening gives `f(R−P)<1/12`; subtracting these from the recapture travel yields `f(P−N)>23/42`. With `y(P−N)<1/4`, it follows that `46*y<21*f` (CoreV1 lines 251–303, 324–355; exact proof bodies at the theorem beginning line 103).

The fresh strip and f's actual selected opening at R give the exact phase bounds `k−1/8<f*R<k−1/24`, hence `1/6<f(S−R)<1/4`; `S−R<7/60` follows from `f>15/7` (lines 324–340). Since the paid K return gives `3*f<c`, c travels more than `1/2` during this step. The theorem correctly does **not** claim c is clear at S: if c is active there, it requires the additional `c*(S−R)>3/4` recapture condition (lines 342–346). This is conditional recapture bookkeeping, not an exclusion of the c branch.

y is clear at S from its phase at P and the strict cumulative travel `y*(S−P)<3/32+21/184<3/4` (lines 347–359). f is clear at its own S opening. x and the anchor are cleared at S only when active at R, by retention under the actual f-selected maximum; a clear-at-R anchor entrant or other reader remains in the selector outcome. Thus S is either lonely or has the actual next selector, with ties and other active readers retained. The raw join removes a lonely S only for `S∈(1/8,7/8)`; `S≥7/8` remains a valid alternative (JoinV1 lines 73–89 and its postprocessing).

The conditional c-selected S→T lemma uses its explicit actual move premise. It clears f from f's own phase, y from its phase at P plus the named S→T travel, and c at its opening; it continues the selector dichotomy. No general later-step bound is claimed.

## Scope

This is one branch after the c recapture: f is clear at P, active at R, and selected at R. The derived `46*y<21*f` and fresh strip are not a proof of branch feasibility, nor is feasibility needed for this conditional branch theorem. The exact fresh-strip occupancy remains open; c may recapture at S, and b, outsiders, and other fresh entrants remain in the selector alternative. The report's comparison to the LOW y-at-N mechanism is valid as the same local recapture/selected-opening pattern with different actual readers and phase data; no new universal law, budget, window, or physical-membership theorem is asserted.

This source is distinct from H1's active-y-at-M/N word: the actual K selector here is f, and the derived local comparison is `46*y<21*f`, not H1's `3*b<y` or `P<314/399`.
