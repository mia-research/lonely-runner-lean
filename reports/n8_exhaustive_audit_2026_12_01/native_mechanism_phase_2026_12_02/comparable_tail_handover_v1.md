# Comparable-tail native handover audit — v1

Rules: 1, 6, 8, 9, 13, 15, 18, 20, 22.

## Scoped target domain and consumer

The audited application domain is the three quantified premises left by `Fresh.ChainBoxReplay.classical_tail_obligations_suffice` in `reports/n8_retrospective_2026_12_01/recovered_branch/GlobalTailAssembly.lean:88–118`:

1. pinned monotone `g` with `SurvivingGlobalTail g`, an `ExactFourType N g`, and `NearKernelType N₅ E₅ (g₂,…,g₆)`;
2. the same, with `NearKernelType N₆ E₆ (g₁,…,g₆)`;
3. the same, with `g₄≤B` and `g₆≤27B`.

All three consumer outputs are `ClearAnyTime g`. `SurvivingGlobalTail` (`:58–66`) contains no `BandClearPoint`, `51<g₆`, `17<g₅`, and the five strict comparable inequalities: `g₄<(25/3)g₃`, `g₅<6g₄`, `g₆<7g₅`, `g₆<27g₄`, `g₆<75g₃`. The failure-to-tail theorem (`:68–78`) supplies this structure from failure of arbitrary-time clearance. The current route therefore needs a forced clear-time/cascade handover on one of these named domains, rather than a second generic mover law.

`NearKernelType` in `docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/BufferedSectors.lean:11–15` means proximity within a fixed error `E` to a positive vector in a rank-`n−4` kernel of one of finitely many four-row tables. It does not state exact equality to that vector, phase-window membership, a physical reader's captured status at a specified cascade state, or clearance of the complementary readings. `ExactFourType` is a separate exact rank-four row-image condition on the full seven-reading tuple. These are the actual conditions passed by the consumer; no specific `N,E,B` domain theorem here was found that turns them into the required phase profile.

## Paid plane checks

The previously paid exact planes were checked before calling the tail domain wholly unpaid. The recovered historical source `historical_route_candidates_v1/9f8bb3c17b8edfd4e9eecd9a947797232c6e32b5.lean` proves `secondDifference_kernel_clear`: a normalized ordered tuple in the *specific* consecutive second-difference kernel is reconstructed as `arithmeticPlane (g 1) (g 2-g 1)` and receives `BandClearPoint` from `ArithmeticPlaneReplay.arithmeticPlane_clear`. Such a tuple cannot satisfy `SurvivingGlobalTail.noBand`. This is a real cleared subtype of the consumer domain, not a discharge of arbitrary `ExactFourType` or approximate five-/six-reader kernels.

The recovered historical source `historical_route_candidates_v1/f5fc7e37e516d129145ff3cde88904923ba77055.lean` proves `additivePlane_exact_four` and `additivePlane_cascade_fixed` for the named additive family with `1≤d≤c`; it also states that normalized sorted readings in that additive kernel land. This supplies a distinct exact-family result, but does not map all rank-four tuples or near-kernel witnesses to that additive family. These two source files are historical artifacts, not current `LonelyRunnerFresh/Fresh` imports; no new current freshness or dependency status is claimed. The exact current source search located no declaration applying either plane theorem to the three residual consumers.

## Native law comparison: what is proved and what is missing

The actual one-reader physical step is already paid in `Fresh.NativeOneReaderDeformation.physical_deformation_step:179` and `physical_deformation_move_iff:184`: when one speed changes and the others freeze, the next opening is the maximum of the frozen group step and the moved reader's labelled opening; the unchanged move test is exactly the labelled face inequality. `NativeFixedPrefixTransport.prefix_same_iff_faces:26` and `first_failed_face_changes_next` give exact face/tie behavior for a supplied prefix. `RatioDecisions.cascade_locally_determined:230` transports a supplied finite set of consulted comparisons. These are general laws; none of those statements supplies the needed prefix, its first failing reader, or a core clear point from `SurvivingGlobalTail ∧ ExactFourType ∧ NearKernelType`.

The most relevant native handovers have stronger local inputs:

- `NativeComparablePair.selected_resolution` and `resolution` require positive `a,b`, a selected opening `G`, and ratio conditions `a≤3b` and `b≤3a` (for `resolution`). At `G`, it cases on `InWay a G` and `InWay b G`; when both are captured, it compares labelled openings and assigns equality to the `b`-opening-first branch. At `H=labelledOpening a G`, it retests `InWay b H`. A return causes the second opening `F`; no return gives the fixed/clear face at `H`. The conclusion is loneliness of the two-reading set, plus movement and slow-reader-window retention. It has no complementary core hypothesis/conclusion.
- `NativeComparableFastPair.pair_relay` requires actual `InWay f T`, a selected maximum `hmax` for every other captured pair member, `f≤3g`, and `hcore`: every core reading is clear at every `R∈[T,T+1/(4f)+1/(4g)]`. It compares the exact next opening. A tie satisfies `hmax` and selects `f`; if `g` is captured at `U`, it takes `g`'s next opening and the factor-three inequality clears `f`; if not, it fixes at `U`. The endpoint fixes only after `hcore` is applied at the terminal point.
- `NativeComparableFastTriple.clear_through_two_exits` uses `2a≤3b`, `2a≤3c`, and actual successive captures `b` at `nextOpening a T`, then `c` at `nextOpening b (…)`; strict `InWay` means an exact lower window boundary is clear. `fixes_after_three_exits` additionally requires `b≤3c` and the whole core clear at the third exit. It proves `a` has left its way by the third opening but does not derive that opening sequence or core premise from the residual domain.
- `NativeComparableFourthTail.local_displacement` requires explicit fast-rate inequalities, four named successive `InWay` captures, an endpoint `F` no earlier than the fourth labelled opening, and a strict tail gap `hpair`. It turns them into `0<F−V` and `d(F−V)<1/4`, hence `slow_quarter_window` transports a slower reader's closed clear window. The theorem does not select those readers or prove the initial closed windows from the three global consumer conditions.

The survivor's inequalities do not themselves imply the pair/triple ratio hypotheses. As a rational witness to that algebraic point (not asserted to be in a near-kernel or a no-band family), `(g₀,…,g₆)=(1,2,4,6,10,20,80)` is ordered, has `g₆>51,g₅>17`, and satisfies all five displayed strict comparable inequalities, while `g₆>3g₅`. Thus applying pair/triple rules requires a further exact split/implication, not just the surviving inequalities. Pairwise ratio bounds alone would still leave the entry/max/whole-core obligations above.

## Exact unpaid implication

For one of the three named residual consumers, the missing application is a theorem that starts with its **actual** pinned tuple plus its exact/near-kernel and survivor hypotheses, then either yields `ClearAnyTime g` directly or derives all premises for an existing native relay: (i) which physical reader first enters `InWay` from the actual cascade state and its exact opening label; (ii) maximum-opening comparison against every other captured reader, including the equality face; (iii) the exact subsequent return/nonreturn branches and their strict/closed boundary assignments; and (iv) clearance of the frozen/core readings at each required handover endpoint. A conditionally stated `hcore`/`hmax` theorem does not discharge this implication.

This is a source-supported boundary of the current route, not a claim that no other discharger exists. The arithmetic-plane and additive-plane subfamilies above are explicit exceptions already discharged historically; they must be removed from any residual before proposing further work. No new population, numeric sample, generic theorem, Lean source, or compiler run was added for this audit.

## Status

- **[S] Source:** declaration bodies and consumer hypotheses above were read from the named current/recovered files; hashes recorded in `comparable_tail_handover_sources_v1.json`.
- **[TREE] Existing native laws:** source statements/body cases inspected; no new application is claimed.
- **[TREE / historical] Plane dischargers:** exact bodies read from the two named recovered historical files; they discharge those specific plane families only.
- **[OWED] Application:** no named residual-domain-to-entry/max/core implication established here.
- **[L] Lean:** no new Lean draft or compile was run.
