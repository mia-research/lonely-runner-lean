# Comparable-tail actual trajectory bridge — v5

Rules: 1, 6, 8, 9, 13, 15, 18, 20, 22. Preserves v1/v2/v3/v4. Corrects v2's arrangement-routing labels and fixes the second named-origin max-face algebra in v3; the exact two-handover implication from the actual surviving-tail domain.

## Actual first two handovers forced by the survivor

The abstract finite-set derivation applies to each normalized ordered `g` with the separate hypotheses `g 0=1`, `Monotone g`, and `noBand : ¬ SavedBandClearPoint g`, matching all three comparable-tail consumers. `SurvivingGlobalTail` itself has no pin/order fields. The derivation uses only those separate pin/order premises and the saved noBand field. It does not assume an `ExactFourType`, a near-kernel approximation, any speed ratio, a supplied `hcore`, or a selected-reader profile. It is stated for `D=image g` as a finite positive reading set and does not assume that g is injective or already supplied as a physical arrangement.

Write `D = Finset.univ.image g` and `T=1/8`. Since `g` is monotone and `g 0=1`, every `d∈D` satisfies `1≤d`. We have `g 0*T=1/8`. Apply `Fresh.NativeAnchorBranchIff.exists_branch` (`LonelyRunnerFresh/Fresh/NativeAnchorBranchIff.lean:69`) with anchor `a=g 0=1`, integer label 0, and state T. Its exact fixed/move equivalences are `fix_iff:45` and `move_iff:10`; the labels are `ceil(x−7/8)` (`NativeEntryLabels.label:10`) and `label_entry:35` supplies their closed interval faces. These native named-origin lemmas explain the branch and cross-product max faces at source level; the root-checked formalization uses `Cascade.isMove_step` directly and does not import `NativeAnchorBranchIff`.

- Its fixed branch, by `fix_iff`, says `1/8 + label(d/8) ≤ d/8` for every d∈D. `label_entry` gives `d/8≤label(d/8)+7/8`. Hence `Localisation.clear_of_window` (`Localisation.lean:91`) gives `distInt(d/8)≥1/8` for every d, making R=1 a `BandClearPoint` (`BandNoCarve.lean:37`) (s=1 meets 1≤s≤15 and s≤7). This contradicts the saved noBand premise, which has the exact `BandClearPoint` shape.
- Therefore the first actual step moves. For a selected `b∈D`, put `J=label(b/8)`. The moving branch and `label_entry` give `J−1/8 < b/8 < J+1/8`, so `InWay b T`. `NativeAnchorBranchIff.move_iff` supplies the actual `IsMove D T B` with
  `B=(J+1/8)/b`,
  and the maximum-exit comparisons for every `d∈D` are
  `(label(d/8)+1/8)*b ≤ (J+1/8)*d`.
  The checked result records `IsMove`; its native step witnesses a maximum among captured readers, with weak inequalities so exact opening ties are included. The label cross-product display above is a source-level named-origin rendering of that step, not a separate Lean-checked corollary here. This is the actual cascade setter, not a chosen proxy reader.

The same strict interval forces `J≥1`: if J≤0 then `b/8<J+1/8≤1/8`, contradicting `b≥1`. It also gives `b>8J−1` and `b<8J+1`. Thus the first normalized endpoint `R₁=8B=(8J+1)/b` obeys

`1 < R₁ < (8J+1)/(8J−1) ≤ 9/7 < 7`.

At B the selected b is exactly clear: `bB=J+1/8`, a closed clearance boundary. The original anchor `g 0=1` is also clear at B: `B=R₁/8` and `1/8<B<9/56<7/8`, so its phase remains inside the closed clear window for integer 0. If every reader were clear there, R₁ would be a BandClearPoint, again contradicting the saved noBand premise. So some reader is actually in `InWay` at B, and it cannot be b. Split this forced next active reader c by its actual status at T: c was either initially captured and has returned, or it was clear at T and is a fresh entrant. This is a genuine dynamic split; the survivor does not supply an all-core clear premise at B.

Apply `NativeAnchorBranchIff.exists_branch` again at B, with anchor b and `bB=J+1/8`. Its fixed branch is excluded by the same BandClearPoint contradiction at R₁ using the saved noBand premise. Thus the actual next step moves to a selected maximal opening C, with some reader c in Way at B. The named-origin face retains the full anchor term at B:

`(bB+label(1/8+(d-b)B))*c ≤ (bB+label(1/8+(c-b)B))*d` for every `d∈D`.

Integer translation gives `label(1/8+(d-b)B)=label(dB)-J`. Therefore the exact max face simplifies to

`(label(dB)+1/8)*c ≤ (label(cB)+1/8)*d`,

and the selected opening is

`C=(bB+label(cB)-J)/c=(label(cB)+1/8)/c`.

As c is in Way at B, `label(cB)−1/8<cB<label(cB)+1/8`; therefore `0<c(C−B)<1/4`. Since c≥1,

`1 < R₁ < R₂=8C < R₁+2 < 23/7 < 7`.

At C, c is exactly clear at its closed exit boundary. The original anchor remains clear too, since `1/8<C=R₂/8<23/56<7/8`. If all readers were clear, R₂ would be a BandClearPoint, so the saved noBand premise forces another actual active reader at C. This derives two real consecutive handovers and the next activation from each residual tuple, with exact max comparisons and equality boundaries. The short bounds `R₁<9/7` and `R₂<23/7` only place these two actual endpoints inside the already-defined clear-point window, so the saved noBand premise can force the next move; they are local consequences of the first captured label, not a new global time window, cap, or move budget. It does not determine which reading is active at B or C, or prove the whole core clear there; in fact the saved noBand premise proves the whole core is **not** clear at these endpoints.

## Exact return law on the second handover

The abstract finite-set derivation establishes the two move states but does not directly instantiate `NativeTwoSetterPacket.old_setter_return_late` (`LonelyRunnerFresh/Fresh/NativeTwoSetterPacket.lean:79`), whose hypotheses are physical (`IsArrangement v`, subject k, and runner indices). That application is valid conditionally after supplying a physical lift: positive m, an actual arrangement/subject with the normalized disparity image exactly `D=image g`, and runner representatives for the distinct selected values b and c. Under that lift, time rescales by `t_phys=t_norm/m`; products, opening order, ratios, and advance/label comparisons are preserved. If those lift data are unavailable, porting the return algebra to the finite-set abstraction remains pending. Given that physical-lift premise, b is in Way at T, `T→B` is its actual opening move, c is in Way at B, and `B→C` is the actual next move to c's opening. If b has positive advance from B to C, the paid theorem yields:

- `3*c < b`;
- c's advance from T to B is exactly one;
- `label(c*T)+19/24 < c*T`.

Under the same physical-lift premise, on the complementary closed phase face `c*T≤label(c*T)+19/24`, `entry_phase_retains_old_setter` (`NativeTwoSetterPacket.lean:128`) forces b's advance from B to C to be zero. Equality belongs to this zero-advance branch. Thus a return of the old first setter is not a free branch: it has a strict speed/phase signature. Other readers at C still have to be classified by whether they were in Way at T or entered later; `DoubleHighRecoveryClass`/`CohortPhaseRecoveryClass` require their stated actual cross-product comparisons when a previously clear outsider advances. The abstract tail consumer does not derive those comparisons for every other reader merely from the saved noBand premise, and the physical-lift premise itself is a caller obligation.

## Correction to v2 route map

`NativeArbitraryFourthArrangement.class_into_canonical` routes `hqt : InWay q T` at its earlier T endpoint to `NativeFastSecondResetArrangement.class_into_canonical` (source lines 67–69), not to FastSecondReturn. In the later `s`-captured branch, its `hqG : InWay q G` case is handled inline using `NativeLargeFourthTail.returned_second_above_third`, `third_window`, `pair_last_move_and_clear`, and `NativeLargeFourthTail.minimum_window/local_displacement` (approximately lines 129–173). Its `¬hqG ∧ hrG` case invokes `NativeComparablePair.selected_resolution r q G`; the remaining ¬rG case uses reset-tail clearance. `NativeFastSecondReturnArrangement.Class` is a separate actual class, not a callee of this arbitrary-fourth branch. `NativeFastSecondFourthArrangement` is another distinct profile.

The upstream profile classes therefore already have detailed downstream branches. What the two-step derivation supplies from the actual tail is only the first two selected handovers and one forced active reader after each; it does **not** supply their richer `V,t,u,a,b,c,e` anchor/outsider-window profiles. In particular it does not prove the all-outsider clearance or fresh-return comparison fields required by `NativeArbitraryFourthArrangement.Class`, `DoubleHighRecoveryClass`, or `CohortPhaseRecoveryClass`. This is the precise residual implication to attempt next: use the forced actual first two maxima and their captured/clear split to establish one such paid class (or continue by another exact native route), including the displayed return signature and outsider cross-product faces. No conditional `hcore` wrapper discharges it.

## Other paid exclusions and scope

The exact arithmetic second-difference kernel and additive plane are already excluded by the specific historical dischargers documented in v1; they are not generalized to all `ExactFourType`/near-kernel data. This two-step implication is broader than either plane and does not depend on them. The original three consumer quantifiers (`five-reader near-kernel`, `six-reader near-kernel`, and capped`) still ask for `ClearAnyTime`; no all-family completion is claimed.

- **[D] Exact derivation:** source-level composition of `NativeAnchorBranchIff.exists_branch/move_iff/fix_iff`, `label_entry`, `clear_of_window`, `BandClearPoint` (`BandNoCarve.lean:37`), and the saved noBand premise; exact rational endpoint bounds above.
- **[TREE / conditional] Paid actual returns:** `old_setter_return_late` and `entry_phase_retains_old_setter` apply only after an actual physical arrangement/subject and normalized-image/time-rescale lift are supplied. The first-two finite-set handovers alone do not supply that lift.
- **[TREE] Routing:** current arrangement source bodies inspected; corrected callee paths above.
- **[OWED] Further continuation:** derive a listed actual arrangement profile's full outsider/return conditions from these dynamic states, or continue the exact forced cascade through another supported rule.
- **[L, parent-owned] First handovers:** `ComparableTailFirstMovesV1.lean` theorem `N8Review.ComparableTailFirstMoves.forced_two_actual_handovers` passed isolated check exit 0, standard three axioms; check details are in its `.check_v1.json`. Its `saved_noBand_supplies_first_clear_exclusion` pins the report-local exact clear-point shape to `NoFirstClear` and imports canonical `Fresh.Cascade` only.
- **[L, parent-owned] Ordered-tail application:** `ComparableTailApplicationV1.lean` theorem `N8Review.ComparableTailApplication.normalized_tail_forced_two_handovers` passed isolated check exit 0, standard three axioms; check details are in its `.check_v1.json`. It applies the first theorem using precisely separate pin, monotonicity, and `¬SavedBandClearPoint` premises. Its checked dependency metadata pins the first theorem and canonical Cascade output.
- **[OWED] Broader route:** this checked two-step result does not discharge any of the three family-wide `ClearAnyTime` consumer obligations or establish the physical-lift premise for the separate return theorem. The actual physical return-law application remains conditional on that lift.
