# Independent review: Claude fresh-y recapture, exact-rational scope

Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

This review supersedes the mistaken H1 bound in ReviewV2 and corrects the line-reference typo in ReviewV3. It also replaces the approximate decimal description in ReviewV4 with exact rational arithmetic. Those earlier immutable reviews remain preserved. Findings below use only the exact Claude sources identified here; no H1 theorem or constant is imported.

## Checked sources

- `ClaudeTailFreshYRecaptureDec4CoreV2.lean`, SHA-256 `e199f49353841004a30ac733213d672765ffa40af9d651628a0a56988a270c07`: check exit 0, source hash matches, 19 printed declarations; each uses only `propext`, `Classical.choice`, and `Quot.sound`.
- `ClaudeTailFreshYRecaptureDec4JoinV3.lean`, SHA-256 `3022e20b853892751bfd405baec081d0e71c4e3696c390775379b96323d0dcb9`: check exit 0, source hash matches, one printed theorem with the same standard three axioms. Accepted output SHA-256: `4fccba7f0f1f5bd0d8941dcc4edda690e1cf2cdd73d961412b4623f85c197620`.

## Exact bounds and recapture argument

In CoreV2, `chain_bounds` concludes `N < 2869/4332 + 7/60 + 7/180 + 1/76` (source lines 208–259; its result is destructured at lines 296–298). At lines 300–305, using only `y≥1` and `y*(P−N)<1/4`, the proof obtains

`P < 2869/4332 + 7/60 + 7/180 + 1/76 + 1/4 = 3697/3420`.

This bound is **not** below 7/8. No inequality `3*b<y` is assumed or derived anywhere in this Claude theorem. The conclusion `8*y<3*c` at lines 306–312 follows instead from c's own phase at M, c's actual re-entry at P, and the short c-segment M→N. Specifically, `c*(P−M)>3/4`, `c*(N−M)<1/12`, and `y*(P−N)<1/4` imply `c*(P−N)>2/3`; the final ratio comparison gives `8*y<3*c`.

The R bound is separate: `R−P<7/180` and the P bound above yield

`R < 2869/4332 + 7/60 + 7/180 + 1/76 + 1/4 + 7/180 = 383/342 < 9/8`

(CoreV2 lines 313–318). The proof handles the anchor at lines 338–347: if 1 is in the input set and were active at P, then either P≤7/8, contradicting the closed-window clearance lemma, or P>7/8, in which case actual c-selected retention clears 1 at R while `7/8<R<9/8` would make it active. Thus the anchor is clear at P without asserting P<7/8. If it re-enters by R, the exact face is `P≤7/8<R` (lines 364–370).

At R, c is at its own opening and y is clear by its phase at P and the derived `8*y<3*c`; f and x already active at P are cleared by the actual c-selected maximum, while clear-at-P f/x entrants retain their exact strips. The selector conclusion retains an actual next move or loneliness at R (CoreV2 lines 371–382). JoinV3 preserves a lonely R only with `R≥7/8`, applying `NoFirstClear` only in its strict interior (JoinV3 lines 97–103). The b-selected continuation at Q is a separate conditional theorem and uses an explicitly supplied actual b move (CoreV2 lines 384–419).

## Actual-word scope

JoinV3, lines 55–60, explicitly takes the actual K→L, L→M, M→N, N→P, and P→R moves, alongside the opening identities and in-way conditions; lines 61 onward returns the L→M, M→N, and N→P witnesses. These are branch premises, not consequences inferred from opening identities. The join therefore covers only the specified c-recapture branch of the recorded word. It does not force y's selection at N or c's selection at P from a necessary ratio alone; those selected moves are explicit inputs.

The result does not close the f/x fresh-entry strips, alternative selectors at P, all later outsider branches, or the whole tail. The beyond-7/8 lonely alternative and anchor-crossing face remain explicit; the neighboring ZCode anchor continuation is not claimed here. No universal physical-membership or whole-n8 conclusion follows.
