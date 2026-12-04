# Comparable-tail actual trajectory bridge — v2

Rules: 1, 6, 8, 9, 13, 15, 18, 20, 22. Preserves v1 after parent review required actual dynamic application rather than static ratio examples.

## The upstream actual entry required by the paid native classes

The current actual arrangement route that most closely matches a comparable upper tail is `Fresh.NativeArbitraryFourthArrangement.Class` and its consumer `class_into_canonical` in `LonelyRunnerFresh/Fresh/NativeArbitraryFourthArrangement.lean:13–27`. It is an actual physical `IsArrangement` class, not a rate-only wrapper. It specifies an anchor `d=reading u`, a positive base `V` with `d*V=K`, the next anchor opening `W=V+1/(8d)`, a first selected reading `p` with `p≥8d`, its opening `Z`, then `q` captured at `Z`, `r` captured at `Y=labelledOpening q Z`, and a fifth selected `s`. The other readings have explicit clear bands at V. The body derives `q≥32d`, then splits `3q<r`, `q∈InWay(T)`, the small-fourth case, then the later `s` entry and return cases. The source comment itself says “arbitrary entry remains open.”

This pinpoints the upstream implication still missing for the three global tail consumers: from the consumer's actual arrangement and its first cascade state, derive either a paid actual route class such as this one (or an already paid class for another first-entry order), or finish the cascade by another exact actual route. The global domain in `SurvivingGlobalTail`/`ExactFourType`/`NearKernelType` supplies no stated `V,K,t`, first captured `p`, successive `q,r` captures, or clear bands for outsiders. No such implication was found in the inspected consumer body. This is the still-unclosed application from a named domain, not an assertion that no other native route exists.

## Actual downstream branches already paid inside the fourth-reader class

For precision, the large class's fresh-return branches are already handled conditionally:

1. If `s` is not captured at `T`, strict `InWay` negation gives closed clearance for `s` at T. `own_two_window` clears q; `third_prefix_displacement` and the source's explicit `hcore={q,r,s}` give an isolating endpoint at T, then `anchored_point_into_canonical` finishes.
2. If s is captured at T, set `G=labelledOpening s T`; `own_opening_retained` gives the exact retained phase for r. If q is in `InWay` at G, the entire branch is delegated to `NativeFastSecondReturnArrangement.class_into_canonical`.
3. In that fresh q-return class (`NativeFastSecondReturnArrangement.Class`, lines 13–27), q is captured again at `G=labelledOpening s T`. The next branch tests whether r returns at `U=labelledOpening q G`. If r returns, `old_third_forced_gap` proves the exact large separations used by `NativeFourthReboundTail` (`9p≤4r`, `27p≤4q`); its point and core then give canonical recovery. If r does not return, `¬InWay r U` supplies the closed clear face, the `{q,r,s}` core is explicitly clear at U, and the anchor point gives canonical recovery. The equality boundary belongs to the non-return branch because `InWay` is strict.
4. In the non-q-return branch at G, if r is captured, the source proves `r≤3s`; its `hsmall` negation proves q≤s or else a closed `own_two_window` contradiction. `NativeComparablePair.selected_resolution r q G` then has r captured and q absent, so the pair order is forced without an unknown opening tie; it feeds the explicit three-reader core at F and the comparable fourth-tail displacement. If r is absent, the closed clear face for r and s plus the reset-tail point finish.

`NativeFastSecondFourthArrangement.Class` has a related actual profile, including the fresh q return at T and later reset/reversal/current-pair cases. Those are conditional profile theorems, not implications from the global rank/near-kernel domains.

## Additional paid actual two-setter recovery laws

`NativeTwoSetterPacket.lean` supplies exact facts derived from real two-opening dynamics:

- `high_packet_compact`: at a prior actual move P→U, if i and g are captured at U, the actual advance of i is no larger than g's, and g advanced at least two laps, then `4*reading(i)<9*reading(g)`.
- `old_setter_return_late`: after actual selected g then h openings, if g has a positive fresh advance after the second opening, then `3*reading(h)<reading(g)`, h's first advance is exactly one, and its entry phase at U is strictly above its label plus `19/24`.
- `entry_phase_retains_old_setter`: if that phase is at or below the closed threshold, the old setter's later advance is zero.
- `DoubleHighRecoveryClass` and `CohortPhaseRecoveryClass` route stated actual double-high/cohort profiles to `CanonicalReturnClass`; their outsider obligations are explicit cross-product comparisons. For an outsider initially clear at U but with positive advance after the second opening, these inequalities must be supplied. They are not automatic from the `NearKernelType` definition.

These laws answer whether dynamics can force comparability: yes, once the actual prior move, capture, max-advance, and return hypotheses hold. They do not assert those hypotheses from static sorted gaps alone. In particular the `9/4`-type ratio from `high_packet_compact` is caused by shared capture and actual advance order, not by `g₆<7g₅` or any single survivor inequality.

## Exact fresh-return status and remaining implication

There is no unhandled fresh return **inside** the above fourth-reader class proofs: q's return at G is delegated, r's return at U is split, and the return/nonreturn faces are tested by strict `InWay` with closed clearance in the complement. The broader residual remains open at the upstream dynamic application. Specifically, the tail consumer does not currently derive the grid anchor and first selected opener, establish the actual successive capture/max sequence needed to enter one of these classes, or establish the outsider clear bands/cross-product inequalities. If a selected setter returns after two openings, `old_setter_return_late` forces the strict ratio and phase `>19/24`; the complementary `≤19/24` face forces zero old-setter advance. For initially clear outsiders, the exact additional fresh-return comparison is the cross-product guard in `DoubleHighRecoveryClass`/`CohortPhaseRecoveryClass`. The present tail consumer supplies neither side of this dynamic split.

Paid exact arithmetic/additive planes remain excluded as stated in v1. No finite-population exception is asserted here; this is an implication gap in the continuous consumer domains. No generic law, Lean source, test population, sweep, compiler invocation, or active-source edit was added.

## Evidence status

- **[S] Source:** current class definitions and bodies read directly; source hashes recorded in `comparable_tail_handover_sources_v2.json`.
- **[TREE] Actual dynamics:** exact case split and ratio/phase faces above are source-level statement/body evidence. This is not a new theorem application.
- **[TREE / historical] Plane cases:** the exact arithmetic and additive plane subfamilies remain separately credited at the scopes in v1.
- **[OWED] Consumer bridge:** derive an actual native entry profile (or directly finish isolation) from each remaining `classical_tail_obligations_suffice` consumer. The fresh-return branch after a successful profile is already handled in the cited classes.
- **[L] Lean:** no new Lean draft or compile was run.
