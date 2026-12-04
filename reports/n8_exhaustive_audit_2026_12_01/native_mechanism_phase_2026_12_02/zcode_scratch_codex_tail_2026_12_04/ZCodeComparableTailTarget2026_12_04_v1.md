Rules: 1, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 22.
# Comparable tail: target and paid boundary — 2026-12-04 v1

[OBS] Source analysis only; no compiler, experiment, population or proof run. Paths below are relative to `/Users/trentpalelei/Desktop/Math Ex`; `R = reports/n8_exhaustive_audit_2026_12_01`, `D = R/native_mechanism_phase_2026_12_02`, `F = LonelyRunnerFresh/Fresh`, `H = reports/n8_retrospective_2026_12_01/recovered_branch`. Grades: [L] checked Lean statement at its stated scope, using existing check evidence; [OBS] source observation or explicit logical reading, without a new checked declaration; [OWED] unsupplied assertion. This note does not upgrade historical source inspection to a fresh dependency check.

## 1. THE TARGET

[OBS] The owner's target is individual isolation for every subject of every positive, pairwise distinct physical arrangement; `ACTUAL_REMAINING_WORK_v3.md` expressly adds no first-isolation formula, setter word, fixed window, uniform move budget or global cap. A particular terminal consumer can nevertheless request a stronger premise. Those two levels must stay separate here.

[OBS] The exact current tail consumer is `F/FilterAssembly.lean:1102`; unfolded through `F/FilterSkeleton.lean:193,145` and `F/KTaxonomy.lean:172`, its universally quantified proposition is:
```lean
∀ v : Fin 8 → ℝ, IsArrangement v → ∀ (k : Fin 8) (m : ℝ),
  IsDmin v k m → (∃ d ∈ disparitySet v k, 49 * m < d) →
  ∃ N : ℕ,
    StabilizesAtMin (disparitySet v k) (1 / (8 * m)) N ∧
    InWindow01 m (cascadeSeq (disparitySet v k) (1 / (8 * m)) N)
```
[OBS] `IsArrangement` means eight positive injective speeds; `disparitySet v k` is the finite image of the seven absolute speed differences from subject k, allowing equal readings; `IsDmin` says m belongs to that set and is no greater than any member. Thus m is positive. The tail premise says some disparity exceeds 49m.
[OBS] `cascadeSeq ds t₀ n` iterates `step ds` from t₀; `step` chooses the unique `IsMove` target. `IsMove` fixes the instant if every reader is clear, otherwise selects an opening attaining the maximum over ACTIVE readers only, retaining ties. `InWay d t` means `distInt (d*t) < 1/8`; `distInt` is distance to the nearest integer. `nextOpening d t = (ceil(d*t-1/8)+1/8)/d` is that reader's next exit from the way (`F/Framework.lean:120–131`, `F/Cascade.lean:237–275`).
[OBS] `StabilizesAtMin` says the canonical sequence fixes at index N and is strictly increasing at every earlier index; it supplies no uniform bound on N. `InWindow01` says for an integer j with 0≤j≤1, `8*m*T ∈ [8*j+1,8*j+7]`: equivalently the landing coordinate belongs to `[1,7] ∪ [9,15]`, not merely an arbitrary number below 17. These are this consumer's requirements, not extra conditions of n=8.
[L] `F/BandAssembly6.lean:41`, `lonelyRunnerEight_of_band_tail6`, consumes BOTH `BandCertData6` and `TailBelow17`. `BandCertData6` (`F/BandCertDataExt.lean:64`) quantifies over `BandRange`: all seven readings in `[1,49]`, some >17, some =1. It asks for a fixed-R₀, window, seam-plane, pinch or second-window certificate, OR a side-window-vertex certificate. Its soundness yields `OutsideBelow17`, whose physical domain is some disparity >17m and all disparities ≤49m (`F/FilterAssembly.lean:1094`); it does not supply the tail.

[OBS] Define the **comparable restriction** of the displayed tail target by additionally taking a normalized sorted tuple g, with `g 0=1`, `Monotone g`, image `univ.image g = (disparitySet v k).image (fun d => d/m)`, and the five strict comparisons quoted below. It still asks for that exact cascade landing. No checked implication inspected here reduces every current tail input to the historical survivor without the historical acceptance qualifications.

### Historical family and names, quoted at their actual locations

[OBS] `ClearAnyTime` is defined in the historical snapshot `R/critical_path_GlobalScaleSeparation_028b723f_v1.lean:10` (original `Fresh/GlobalScaleSeparation.lean`, blob `028b723f37991a6b7a3002ee14a73015d9ea61cf`):
```lean
def ClearAnyTime (g : Fin 7 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * t)
```
[OBS] `SurvivingGlobalTail` is a STRUCTURE, explaining why the earlier `def` search missed it. Definition: `H/GlobalTailAssembly.lean:58` (also copied at `reports/n8_retrospective_2026_12_01/recovered_source/Fresh/GlobalTailAssembly.lean:58`), namespace `Fresh.ChainBoxReplay`:
```lean
structure SurvivingGlobalTail (g : Fin 7 → ℝ) : Prop where
  noBand : ¬ BandClearPoint g
  aboveBand : 51 < g 6
  sixthLarge : 17 < g 5
  threeComparable : g 4 < (25 / 3 : ℝ) * g 3
  twoComparable : g 5 < 6 * g 4
  lastComparable : g 6 < 7 * g 5
  topComparable : g 6 < 27 * g 4
  fourthComparable : g 6 < 75 * g 3
```
[OBS] Both names were found only in recovered historical source/snapshots among the searched current/recovered trees, not as current declarations in `LonelyRunnerFresh`. Below `Residual g` is NOTE SHORTHAND for these eight fields with the report-local `SavedBandClearPoint` in place of `BandClearPoint`; their displayed existential definitions coincide (`D/ComparableTailFirstMovesV1.lean:14`, `F/BandNoCarve.lean:37`). It is not a new Lean definition or import.
[OBS] The historical noBand field excludes a witness `∃ R, 1≤R ∧ R≤15 ∧ (R≤7 ∨ 9≤R) ∧ ∀i, 1/8≤distInt(g i*(R/8))`. Pin/order separately imply every reading ≥1; neither pin nor order is a field of the structure. The family permits tied readings. No exact-four or near-kernel premise is part of this family's definition.
[OBS] `H/GlobalTailAssembly.lean:87`, `classical_tail_obligations_suffice`, asks for `ClearAnyTime` on three further restrictions of this survivor: exact-four plus five-reading near-kernel, exact-four plus six-reading near-kernel, and exact-four plus the dispatcher's bounded alternative. It is a historical conditional route to `LonelyRunnerEight`, not a theorem discharging current `TailBelow17`; its `normalized_band_through51` uses the recorded unverified cap49 acceptance gate. Preserve that qualification.

## 2. THE PAID BOUNDARY

[L] The following checked statements apply without caller-named readers or supplied moves; existential readers in their CONCLUSIONS are actual active maximum selectors. All use `ds = univ.image g` when applied to the normalized family.

| Grade | Theorem and file under D | Exact input domain | Forced conclusion |
|---|---|---|---|
| [L] | `normalized_tail_forced_two_handovers`, `ComparableTailApplicationV1.lean:9` | `g 0=1`, `Monotone g`, `¬SavedBandClearPoint g`; no comparable/numeric guards | ∃b,c∈ds, b≠c, actual `1/8→B→C`, B=`nextOpening b (1/8)`, C=`nextOpening c B`; b active initially, c at B; `1/8<B<9/56`, `B<C<23/56`; each setter clear at its own opening; ∃e≠c active at C. |
| [L] | `normalized_tail_third_handover`, `TailThirdHandoverV2.lean:135` | Same pin/order/noBand only | ∃b,c,e∈ds with the first three actual moves, e≠c. If c was initially active: `3*b<c`, b clear at C, e≠b. Otherwise e is new relative to b,c, OR e=b with `3*c<b`, c initially clear and ∃K∈ℤ: `K+19/24<c/8≤K+7/8`, `abs(c*B-(K+1))<1/8`. |
| [L] | `step_or_lonely`, `ZCodeTailKOneActiveDec4CoreV2.lean:140` | Any ds and instant P | `LonelyAt ds P ∨ ∃q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P)`. This is an actual next-step alternative, not eventual clearance. |
| [L] | `second_window_forced_three_handovers`, `ZCodeTailKAnchorAfterDec4V3.lean:304` | `NoSecondClear ds`, every member ≥1; supplied on the whole pin/order/noBand family by `saved_noBand_supplies_second_clear_exclusion` | ∃v₁,v₂,v₃∈ds, actual `9/8→V₁→V₂→V₃`; non-anchor setters, consecutive ones distinct, `V₁<11/8`, `V₂<13/8`, `V₃<15/8`, anchor clear there; same returned-second/repeated-first split. Does not show the original cascade visits 9/8. |

[OBS] Evidence: corresponding `*.check_v1.json` exit 0 and standard axiom rows; the first, third-handover and anchor-V3 source hashes match those records. V3 has its own check/review (`ZCodeReviewAnchorAfterV3_2026_12_04_v1.md`); v13 handover's earlier uncompiled ANCHOR V1 status must not be transferred to V3. Common41 remains the handover's integrated frontier.
[L] Later conditional statements are useful but outside the table's universal-input boundary: CoreV2's `actual_history_*` lemmas retain explicit activation/opening histories and ratios; BeyondW1V1's `leaf_A1/A2/A3_resolves_beyond_w1` retain their numeric, phase and entry premises. Their outcome is lonely, genuine actual outsider, or actual anchor return, with local Q<2357/2508<9/8. These endpoint statements do not themselves establish every preceding selected edge; Common41's composition preserves actual chains only on its stated branch premises.
[L] AnchorV3's `anchor_return_normalized_second_window_continuation:455` additionally takes b>19, c>19/3, `1/8<K≤Q`, `7/8<Q<2357/2508`, anchor active Q and actual `Q→9/8`. It derives shifted handovers; it does not derive those entry premises for every comparable input, identify all old/outsider setters, or continue universally past V₃.

[OBS] The separated results have a different exact output domain: snapshot `GlobalScaleSeparation:45`, `clearAnyTime_of_last_gap`, takes positive monotone g and `7*g 5≤g 6`, calls `NativeOrders.clear_seven`; `:79`, `clearAnyTime_of_pair_gap`, takes `6*g 4≤g 5`, uses `appendPair:63` and `NativeOrders.clear_six`. Both conclude arbitrary-positive-time weak 1/8 clearance, including equality boundaries; neither states first-two-window landing. `comparable_top_of_failure:174` gives the five strict opposite comparisons from FAILURE of arbitrary-time clearance, not merely failure of a band witness. Evidence and historical-check qualification: `R/remaining_proof_separation_evidence_v1.json`, `R/small_n_bridge_reconciliation_v2.md`.
[OBS] NStar correction: `nStarK_succ_fast` has a fast-added-top hypothesis; NStarK6 alone does not discharge unrestricted NStarK7 on this comparable family. `F/TailDispatchRebuilt.lean:226,309` directly assumes/uses `closeResidue`; its body does not obtain that field from its NStar field. Arbitrary-time lower-order clearance also does not imply optional all-B `StrictSixPrefix` localization into `(1/8,7/8) ∪ (9/8,15/8)`.

## 3. THE OPEN CORE — NOT UNDERSTOOD

[OWED] No smaller universal forcing statement S was identified in these sources. The honest budget-free **witness specification** for the historical family is the following `S_iso`; calling it a discovered mechanism, or claiming that paid words imply it, would overstate the evidence:
```lean
∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → Residual g →
  ∃ T : ℝ, 0 < T ∧ LonelyAt (Finset.univ.image g) T
```
[OBS] `LonelyAt ds T` unfolds to every member's reading being ≥1/8 from the nearest integer. Thus `S_iso` is exactly the remaining arbitrary-time witness obligation, with no named readers, supplied moves, fixed time/move budget or extra cap. It supplies the historical three inputs by forgetting their extra kernel/dispatch restrictions; that route still retains its acceptance gate. It does not yet explain why the witness is forced.
[OBS] Consequences already supplied by existing words: existence/uniqueness of the next actual step, initial two/third handovers and their exact branch restrictions; own-opening clearance of each setter; selected active-maximum comparisons; the isolated alternatives at conditional endpoints. No cited statement supplies the existential lonely alternative for EVERY residual input. A third active reader is not a clear point, and an outsider is not isolation.
[OWED] There is NO justified single S here satisfying both the requested budget/window-free mechanism condition AND sufficiency for the displayed current terminal consumer. The shortest honest separation is (a) `S_iso`, arbitrary-time witness forcing, and (b) the current route's separate landing-placement/domain join to the displayed tail proposition. Part (b) is recorded as an unpaid consumer requirement, NOT offered as a compliant S or made a condition of n=8. They cannot be merged by the existing words: they have different witness domains.
[OBS] In particular, arbitrary-time `LonelyAt` gives a cascade fixed point through the existing bridge but supplies no first-two-window position. On `Residual g`, a first-two-window landing would itself contradict its noBand field. Thus proving residual emptiness for this stronger route is stronger than `S_iso`; noBand plus eventual clearance is not contradictory. Replacing S by a termination assertion, a window witness, or `Residual g → False` would respectively change its explanation or conceal the stronger localization obligation. None is packaged here as the missing native mechanism.
[L] `F/Cascade.lean:191,225,237,251,268,310` already gives no overshoot towards a SUPPLIED lonely instant, self-move iff lonely, unique/existing moves, the actual step, and localization of a move to openings below a SUPPLIED lonely instant. These implications do not create that lonely instant. `F/FilterAssembly.lean:783` converts a supplied normalized first-two-window clear point to the stronger terminal landing; its existing lonely-point bridge carries [PROVISIONAL: counting tool]. Reuse it only at its actual input strength.
[OBS] For physical application the join must retain v, positive/injective arrangement, subject k, positive d_min m, equality of the normalized image, and time rescaling `T ↦ T/m`. This preserves the original moving runners; normalized 1 is a disparity, not a stationary physical runner. Historical `classical_of_normalized_anyTime` explicitly performs sorting/image and rescaling; current `stabilizes_norm`/clear-point transport handles the stronger route. No universal schema/domain membership follows merely from having these transports.

## 4. RULE-22 TRIPLE

1. [OBS] **Distinguishing feature:** the comparable survivor has all five strict ratio inequalities, plus historical aboveBand/sixthLarge/noBand restrictions. In particular it fails both paid separation premises. This follows by the exact strict negations, not from a sample count; it is not an isolation counterexample.
2. [L] **Known forcing:** pin/order/noBand forces active maximum selectors b,c,e and the returned-second/fresh-entry restrictions in the table; at a genuine supplied anchor return, the shifted three-handover law applies. [OWED] What forces a lonely witness on the whole family remains unidentified; the existing alternatives permit continued handovers.
3. [OBS] **Same or different:** the local rule remains the same active-reader maximum-opening rule, and checked V3 translates its handover algebra to anchor phase 1. The separated lower-order append statements cannot be applied because their rate inequalities fail. [OWED] No derivation identifies the universal witness mechanism as the same extension or a different one. Under rule 22 the comparable witness mechanism is **NOT UNDERSTOOD**; shifted algebra alone does not settle that question.

## 5. AT MOST THREE CONCRETE LEAN TARGETS, RANKED

[OBS] These are specifications for review, not new Lean declarations. Targets 1–2 expose paid facts at canonical entry states; they are assembly consequences, not newly missing mathematics. No honest smaller forcing lemma for target 3 was found.

| Rank / grade | Entry and hypotheses | Forced conclusion to state | Paid reuse / consumer |
|---|---|---|---|
| 1 / [OBS] consequence; new declaration [OWED] | Whole pin/order/Residual family; `ds=univ.image g`, `Tₙ=cascadeSeq ds (1/8) n` | ∃b,c,e∈ds: b active T₀, c active T₁, e active T₂; `T₁=nextOpening b T₀`, `T₂=nextOpening c T₁`, `T₃=nextOpening e T₂`, actual edges and the exact third-setter split from the paid theorem. | `normalized_tail_third_handover`, `isMove_unique`, `cascadeSeq_isMove`; consumer: actual-history adapters, without caller-supplied moves. Preserve witnesses/ties; do not reprove handover algebra. |
| 2 / [OBS] consequence; new declaration [OWED] | Same family, arbitrary canonical index n satisfying `Tₙ=9/8` (a conditional actual entry, not assumed universal reachability) | ∃v₁,v₂,v₃∈ds with `Tₙ₊₁`, `Tₙ₊₂`, `Tₙ₊₃` equal to their successive openings, actual edges and exact shifted third-setter split; no assumption that old readers are clear at Tₙ. | `saved_noBand_supplies_second_clear_exclusion`, `second_window_forced_three_handovers`, determinism; consumer: any actual anchor-return branch. This does not imply a repeat rule or eventual isolation. |
| 3 / [OWED], core NOT UNDERSTOOD | Every pin/order/Residual input, including every actual outsider/return alternative; no chosen word as hypothesis | `∃ T>0, LonelyAt ds T` — `S_iso` itself. A smaller intermediate with justified sufficiency is not named. | Reuse targets 1–2 and conditional endpoint laws wherever their hypotheses follow; consumer: historical `ClearAnyTime` obligations and physical per-subject isolation after the explicit join. Current `TailBelow17` additionally needs its separate stronger premise; no claim that 1–2 force 3. |

[OBS] Definition of done for this item: a checked universal witness-forcing result over the actual comparable family, with its physical joins and chosen terminal consumer discharged at their exact strength. The present source analysis identifies the paid prefix and the unsupplied witness; it does not supply that universal mechanism, stronger terminal placement, or historical acceptance gate.
