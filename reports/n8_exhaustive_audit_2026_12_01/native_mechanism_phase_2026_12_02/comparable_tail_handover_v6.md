# Comparable-tail third activation: captured-setter exclusion — v6

Rules: 1, 8, 9, 13, 15, 18, 22. This is a report-only continuation of [v5](comparable_tail_handover_v5.md); it preserves all prior versions and adds one exact consequence from the actual first maximum. No compiler, source edits, new population, or sweep was used.

## Captured-at-T split forces the first setter to stay clear at C

Use the exact first two actual handovers and notation already established in v5: normalized `T=1/8`, selected first reader `b`, first opening `B`, selected second reader `c`, second opening `C`. Thus `bT` lies strictly in its initial captured window with `J=label(bT)`, `bB=J+1/8`, and the first actual maximum has `nextOpening(d,T)≤B` for every reader `d` in Way at T. At B, `c` is in Way and is distinct from b.

Consider the initially captured branch `c∈Way(T)`. Set `L=label(cT)` and `O_c=nextOpening(c,T)=(L+1/8)/c`. The actual first-max comparison gives `O_c≤B`. Since c is in Way at B, choose an integer `n` with `|cB−n|<1/8` (the exact `InWay` characterization is `RatioDecisions.inWay_iff_exists`, source line 38). We have `cB≥cO_c=L+1/8`. Consequently `n≥L+1`: if `n≤L`, then `cB<n+1/8≤L+1/8`, a contradiction. Therefore

`c(B−O_c) = cB−(L+1/8) > n−1/8−L−1/8 ≥ 3/4`.

Also `O_c>T`, because a captured reader's next opening is strictly later than T. Hence `c(B−T)>3/4`.

For the first setter, `b(B−T)=J+1/8−bT`, and `J−1/8<bT<J+1/8`, so `0<b(B−T)<1/4`. Combining the two strict inequalities gives

`c/b = c(B−T)/(b(B−T)) > 3`, or equivalently `3b<c`.

The weak first-max tie `O_c=B` has not been dropped: it would give `cB=L+1/8`, which is exactly clear, contradicting the strict `c∈Way(B)` premise. The initial status split is exhaustive: if c is not in Way at T, it is clear there, including the closed `1/8` boundary, and belongs to the fresh-at-T branch.

At C, c is clear at its exact opening boundary. If the original b were active at C, its advance from B to C would be positive (the source theorem `Fresh.NativeReturnSurvivors.captured_implies_return` identifies an active reader at a move endpoint with positive advance). Under a physical arrangement/subject realization of the normalized readings, the paid `Fresh.NativeTwoSetterPacket.old_setter_return_late` (`NativeTwoSetterPacket.lean:79`) would then imply `3c<b`. This contradicts the derived `3b<c`. Therefore in this captured-at-T branch, b's advance from B to C is zero; c is also clear at C. Since v5's actual noBand argument forces some reader to be in Way at C, that forced reader is distinct from both b and c. This is a genuine exclusion of the old first setter from the third activation in this branch, not an all-core-clear claim.

The ratio derivation through `3b<c` is an exact finite-reading-set argument from the two checked `IsMove` handovers and the captured windows; it does not require an injective g or a physical arrangement. The final use of the physical `old_setter_return_late` theorem is explicitly conditional on the physical lift described in v5 (actual arrangement/subject, positive scale, exact normalized disparity image and runner representatives). Without that lift, only the normalized ratio consequence is asserted here; the abstract statement that b is clear at C is not newly claimed.

## Fresh-at-T branch and remaining third-reader split

If c was clear at T, then the paid old-setter theorem still gives a sharp conditional split under the same physical lift. If b advances positively from B to C, it requires all of

- `3c<b`;
- `advance(c,T,B)=1`;
- `label(cT)+19/24<cT`.

Because c is clear at T, its closed entry interval also gives `cT≤label(cT)+7/8`. Thus the return signature's phase is exactly the half-open strip

`19/24 < cT−label(cT) ≤ 7/8`.

Equality at `19/24` is on the zero-advance side: `entry_phase_retains_old_setter` (`NativeTwoSetterPacket.lean:128`) proves b's advance B→C is zero whenever `cT≤label(cT)+19/24`. This source-level paid theorem does not say that every c in the open phase strip actually makes b return; it is a necessary signature for a positive return, with the exact speed inequality above.

In either initial-status branch, c is clear at C and the anchor reader is clear there by v5's short endpoint bound. The saved noBand premise therefore forces a third active reader e distinct from c and the anchor. In the initially-captured-c branch just proved, e is also distinct from b. In the fresh-c branch, e may be b (only on the strict old-setter-return signature) or a different reader. For a different e, this argument does not establish whether e was captured at T, entered between T and B, or entered between B and C, and it does not imply a `DoubleHighRecoveryClass`, `CohortPhaseRecoveryClass`, or other paid outsider-profile cross-product premise. Those are the specific remaining classifications; the finite two-step result and saved noBand alone do not establish them.

## Evidence status and scope

- **[D] Exact derivation:** `O_c≤B` from the actual first maximum; strict return displacement `c(B−O_c)>3/4`; first setter displacement `0<b(B−T)<1/4`; hence `3b<c`. Fractions and boundary cases are exact.
- **[L, parent-owned prior result]** The two actual handovers and noBand-forced activation at C are the accepted checked results listed in v5; this report does not claim a new Lean theorem or rerun the compiler.
- **[TREE / conditional]** The old-setter return signature and its zero-advance complement are paid physical theorems, applied only with the explicit physical lift. The ratio `3b<c` itself is proved at the finite reading-set level.
- **[OWED]** The exact source-supported conditions of a third reader e distinct from b,c that is active at C, especially its origin/status and comparison against the selected openings, remain to be derived before claiming a paid recovery-profile application.
- **[NOT CLAIMED]** No arbitrary physical realization of every ordered normalized g; no universal `ClearAnyTime` result for the three tail consumers; no all-reader clearance at B or C; no new theorem, sample, or population closure.
