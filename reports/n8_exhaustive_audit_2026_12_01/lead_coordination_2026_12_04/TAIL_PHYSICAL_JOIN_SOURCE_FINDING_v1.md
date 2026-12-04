# Tail physical join: checked source finding (v1)

Scope: ARW item 1 only. This is a read-only source reconciliation, not a new Lean declaration or proof credit.

## Checked arbitrary-time route

**[L] `N8Review.Root1PhysicalTransportDec4V1.physical_lonely_of_normalized`**, `native_mechanism_phase_2026_12_02/Root1PhysicalTransportDec4V1.lean:73–88`, is the direct reusable adapter. Its exact inputs are a physical `v : Fin 8 → ℝ`, subject `k`, scale `m`, normalized `g : Fin 7 → ℝ`, the image identity

```lean
Finset.image g Finset.univ =
  Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k)
```

and any `s : ℝ` with `Fresh.Cascade.LonelyAt (Parent2529CascadeV3.readings g) s`. It returns `Fresh.Cascade.LonelyAt (Fresh.disparitySet v k) (s / m)`. The proof is set-image membership plus `d * (s/m) = (d/m)*s`; repeated normalized readings are harmless because both sides are `Finset.image` sets. It does not select a representative for every physical input or prove the image identity.

Compose that checked conclusion with canonical `Fresh.Cascade.isolatedAt_iff_lonelyAt` (`LonelyRunnerFresh/Fresh/Cascade.lean:383`) to obtain `Fresh.IsolatedAt v k (s/m)`. For `Fresh.Isolation v k`, additionally use `s>0` and `m>0`. The latter follows from `Fresh.IsArrangement v`, `Fresh.IsDmin v k m`, and `Fresh.Cascade.disparitySet_pos`; the former is exactly the arbitrary-positive-time witness the normalized family argument must produce. No first-window, TailBelow17, stationary-runner, or move/time-cap premise is required for this route.

A second checked reusable result, `physical_of_normalized_cascadeFixes` (`Root1PhysicalTransportDec4V1.lean:94–128`), takes the same physical data/image identity plus `CascadeFixes (readings g) (1/8)` and returns normalized and physical loneliness/isolation, physical `Isolation`, and physical `CascadeFixes`. Its `CascadeFixes` input is local and is not supplied by the transport theorem. The physical consumer wrappers `Root1PhysicalConsumerDec4V1.root1_physical_isolation_and_cascadeFixes` and `Root2PhysicalConsumerDec4V2.root2_physical_isolation_of_normalized` add their respective `Root1Domain`/`Root2Domain` hypotheses; those domain-specific routes do not discharge the comparable residual in general.

**[L] Provenance:** `Root1PhysicalTransportDec4V1.check_v1.json` exits 0 with five standard-axiom declarations; `IntegratedNativeResultsV28.check_v1.json` checks its transport/consumer imports; `ROOT1_PHYSICAL_VERIFICATION_v1.json` records “checked independently reviewed native actual consumer join,” with review `native_mechanism_phase_2026_12_02/Root1PhysicalReviewV1.md`. The current `IntegratedNativeResultsV48.check_v4.json` exit-0 closure still contains both `Root1PhysicalTransportDec4V1` and `H1PhysicalAdapterV2` by matching source/output/check hashes. V48 itself adds only the normalized crossing/interleaving bridge, not a physical join.

## Why the H1 hull adapter is not the tail route

**[L]** `N8Review.H1PhysicalAdapter.physical_isolation_and_cascadeFixes_of_hull` (`H1PhysicalAdapterV2.lean:13–46`) also concludes actual-subject isolation under arrangement, `IsDmin`, and exact image equality, but requires `H1Hull.Hull g`. That hull guarantees a clear point with `1≤R≤7` (`H1HullClearanceV4.lean:109–123`) and has `g 6≤1175/32`; it is incompatible with the comparable residual's `51<g 6` and no-band condition. This paid finite hull case is not an arbitrary-time adapter for the residual.

## Remaining joins (source-observed, not checked universal facts)

**[OBS]** The normalized comparable family used by the current target is `g 0=1`, `Monotone g` (ties allowed), `¬SavedBandClearPoint g`, and the seven guards `51<g6`, `17<g5`, `g4<(25/3)g3`, `g5<6g4`, `g6<7g5`, `g6<27g4`, `g6<75g3` (`ZCodeTailAnchorWindowDec4V1.lean:24–31`; family definition/interpretation in `ZCodeComparableTailTarget2026_12_04_v1.md`). V48's `whole_family_first_anchor_crossing` (`ComparableTailAnchorCrossingV4.lean:202–214`) applies on the broader normalized pin/order/noBand domain, but proves no lonely point.

Thus the adapter boundary is already paid. For a physical tail input, the outstanding work is (a) produce a normalized seven-slot tuple whose image is exactly that subject's normalized disparity set and establish the relevant pin/order/guard/noBand residual membership, while respecting that physical speeds are positive and pairwise distinct but absolute disparities may tie; and (b) prove `∃ s>0, LonelyAt (image g) s` for that actual family (or another valid arbitrary-time witness). Given (a) and (b), the checked transport plus `isolatedAt_iff_lonelyAt` yields the requested subject isolation directly. Neither is supplied by V48's crossing bridge. The image identity is a caller hypothesis of the checked adapter, not an inferred universal normalization theorem.

**[OBS / historical only]** `reports/n8_retrospective_2026_12_01/recovered_source/Fresh/GlobalTailAssembly.lean:26–49` contains a sort-and-rescale `classical_of_normalized_anyTime` source route from a universally quantified `ClearAnyTime` theorem to physical `LonelyRunnerEight`. It is recovered historical source, outside the current checked Common48 dependency closure; do not import it as proof credit. Its separate classical tail dispatcher also invokes the cap-through-49 gate and stronger kernel/dispatch alternatives (`:87–111`). It is unnecessary for the direct per-subject arbitrary-time transport above and does not close this residual.
