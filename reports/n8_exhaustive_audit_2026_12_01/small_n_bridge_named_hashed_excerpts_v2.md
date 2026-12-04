# Small-n bridge reconciliation v2: named, hashed source excerpts

Rules: 13, 15, 17, 18, 20, 22. This is the authoritative qualified excerpt set. The previous v1 artifact was already revised before this v2 request; its earlier bytes were not preserved.

Hashes are SHA-256 of full source files at inspection time. Excerpts below preserve key declaration/body lines and source line numbers; they do not assert fresh compilation.

## `LonelyRunner/LonelyRunner/LRC/Spec/DoorsN.lean`
SHA-256 `e4aaa9822afab14feb48307e6a0ad261a0816fb57d4cd16f0c7f615f52bb4748`

Lines 259–263:
```lean
def ExistenceAtN (n : ℕ) : Prop :=
  ∀ ds : Finset ℝ, (∀ d ∈ ds, 0 < d) → ds.card ≤ n - 1 → ∃ s : ℝ, 0 < s ∧ Lonely n ds s

def ExistenceAtN_cascade (n : ℕ) : Prop :=
  ∀ ds : Finset ℝ, (∀ d ∈ ds, 0 < d) → ds.card ≤ n - 1 → ds.Nonempty → ...
```

## `LonelyRunner/LonelyRunner/LRC/Spec/OrdersThreeFourN.lean`
SHA-256 `39fbaa12e4f2d9a59f676d85c0c6a65ee62f41ae2fc3996e54902c8316fd7d46`

Proof bodies (lines 24–41, 43–54): `existenceAtN_three` obtains `VersionB.two_diffs (n := 3)` and concludes at iterate 1; `existenceAtN_four` calls `exists_lonely_of_card_le_three (n := 4)`; top theorems apply `lonelyRunnerAtN_of_existence`.

## `RealTransferN` and orders 5–7

- `Spec/RealTransferN.lean`, SHA-256 `ff3d2d930670f030b9bd4753055e5a406af63bfcaa1358315fa0bfd034308ac2`: `existenceAtN_of_nat` takes (i) a whole-number theorem for at most `n+2` readings at threshold `1/(n+3)` and (ii) `ExistenceAtN (n+2)`; if cardinality is below maximum it weakens prior-order clearance; at maximum it treats one commensurability class by the integer theorem and otherwise exact-merges then steps.
- `Spec/RealFiveN.lean`, SHA-256 `b7da3ac520c22f1f9b37161dbe5fe35b4cdeaf7dfeabab14ded572a194fc02c0`: `existenceAtN_five := RealTransferN.existenceAtN_of_nat (n := 2) lonely_five_nat existenceAtN_four`.
- `Spec/RealSixN.lean`, SHA-256 `8e8e339720a883429a4dc976a83d72d4502d22fcac1a83c3a909e5ba44e93aa2`: `existenceAtN_six := RealTransferN.existenceAtN_of_nat (n := 3) lonely_six_nat existenceAtN_five`.
- `Spec/RealSevenN.lean`, SHA-256 `42bebd49193be9533d823f90452ef6993f9c88bcbd6bcae9ee1affc05c934d34`: `existenceAtN_seven := RealTransferN.existenceAtN_of_nat (n := 4) lonely_seven_nat existenceAtN_six`.

## Actual natural/integer proof route inputs

- `Spec/OrderFiveResidualN.lean`: lines 494–541 prove `lonely_five_nat_aux` by strong induction on sum, divisibility descent and `lonely_five_residual`; `lonely_five_nat` specializes it to ≤4 readings.
- `Spec/OrderSixWholeN.lean`: `lonely_six_nat` calls `lonely_five_nat` for sets of size <5 and the five-reading theorem `lonely6_of_lt` for size 5.
- `Spec/OrderSevenN.lean`, SHA-256 `c1d3a5300c6eac04f09eaffd4ceff3131e3e4041a27b93325a1233a41f171754`: lines 207–211 prove `lonely_seven_nat` by enlarging to six and `lonely_seven_card_six`; module header states the latter is a Barajas–Serra 2008 port and “Everything here is proved; no `sorry`, no `native_decide`.”

## Independent native order-seven route

`Spec/OrderSevenNativeN.lean`, SHA-256 `91544cb7b73992c556d6f23b6ba998a5717bf5c6f4b91ea55634d79028fbac58`: lines 1–15 state the alternative certificate route and three finite obligations; lines 21–29 assemble `lonely_seven_nat` and `existenceAtN_seven` using `O7All...` / `OrderSevenGridR...` and those obligations.

Recorded source lineage is corroborated by `docs/n8/transfer_2026_11_11/digests/digest_07.md` E641 and E643: E641 identifies the Barajas–Serra `OrderSevenN` route versus “a second certificate-based order-seven proof ... not ported”; E643 records the certificate-based `LRC.OrderSevenNative.existenceAtN_seven` route and its free port.

`Spec/OrderSixWholeN.lean`, SHA-256 `35e990f6fb9bb5a8baae2ee6559c676d1820d20963b7eb3b7f43a54ae14fe94a`, lines 45–49 dispatches *order-six* cases to `S5Native.lonely_5_native`, `S6Native.lonely_6_native`, and `S7Native.lonely_7_native`. These labels name branches in the order-six proof, not standalone full order-five/six/seven results. `LonelyRunner/experiments/nN/order_seven_axioms.out`, SHA-256 `46c3a949434e8b0e584bd2442aaf93cb67a1996cdd2eb826051a62278895507d`, records standard axioms for the Barajas–Serra route's `lonely_seven_nat`, `existenceAtN_seven`, and top theorem. The broad five-theorem log does likewise for real top statements. The inspected record did not provide a matching direct `#print axioms` transcript for the native certificate theorem; use its logged historical compilation/standard-axiom report only, not as current replay.

## Actual order-seven-to-eight call sites

- `Spec/OrderEightNativeMarginN.lean`, SHA-256 `6f2d716f7679498ad3b514538b8ec2c6d31a1f85e60e9612b03fe373b2681353`: `existenceAtN_eight_of_nat` calls `RealTransferN.existenceAtN_of_nat ... OrderSevenNative.existenceAtN_seven`; `lonely_of_base_card_le_five` calls the same native theorem directly. The module header states it does not assert integer existence at order eight.
- `LonelyRunnerFresh/Fresh/RealFromNat.lean`, SHA-256 `fdbc32a3f5ee086d3a93e208539a5720b424e8bfc051b3d10645c45d015f7c83`: `existence8_of_nat` calls the same transfer with `OrderSevenN.existenceAtN_seven` (the Barajas–Serra theorem), conditional on `NatLonely8`; the docstring marks `NatLonely8` OWED.
- Audit record `docs/n8/transfer_2026_11_11/digests/digest_05.md` E457 and `docs/n8/RUNNING_LOG_order8_v1.md` entries 14610–14658 confirm both source lineages; the latter says the `Fresh` port uses the Barajas–Serra form while `OrderEightNativeMarginN` uses certificate-based native order seven.

## Separate cascade termination route

- `Cascade/SmallOrders.lean`, SHA-256 `80a76ac73fd3c52234e47cb6204548adc7be2bca7292b60a4f1bb81fdb4b875f`: `FewDifferences.two_diffs_stop_within_one_move`, `three_diffs_stop_within_three_moves`; order-4 special result.
- `Cascade/ManyDifferences.lean`, SHA-256 `66d63095577ac3ad50f6ec89153f4faf547c45fcfc981b3e3d64fd023e4d1181`: its module header says stop when `2k<n`; exact theorem `stops_when_twice_card_lt`.
- Exact scope/provenance: `docs/n8/SMALL_N_TERMINATION_STATUS_v6.md`, table §2.1 (orders 3–4 special; four differences for every `n≥6`; general `k` for `n≥max(9,2^(k−1))`).

## Strict-prefix target and exact consumer

- `reports/n8_retrospective_2026_12_01/recovered_source/Fresh/TailStructuralReduction.lean`, SHA-256 `0975b721dd9376ba76746fa1fb11ac2454cace62fea5b8a0a750103029e672a7`: lines 9–13 define `StrictSixPrefix`; lines 30–45 define `complete_tail_dispatch` with premise `∀ B, 1≤B → StrictSixPrefix B` and an initial `TailDispatch ... B 0`; lines 47 onwards prove `complete_tail_dispatch_of_prefix`, supplying the existing append helper.
- `Fresh/BandNoCarve.lean`, SHA-256 `15eae968eefa52f39fdbc0a7bedf136629f6212a7edea29fbc6e88d053ae7233`: lines 37–40 define `BandClearPoint` as a weak `≥1/8` clearance at scaled point `s/8` with `1≤s≤15` and `s≤7 ∨ 9≤s`.
- `docs/n8/ORDERS_3_7_AXIOMS_v1.out`, SHA-256 `e589e894baf302e9572a117c1e5dbe85094685b16a1e55fcf297b1a68967421c`: records `lean_verify` output `[propext, Classical.choice, Quot.sound]`, no nonstandard axioms/warnings for five top real theorems. Explicit scope caveat: named theorem axioms only, not a rebuild/import closure replay.

## Historical cap-49 checker gate

`reports/n8_exhaustive_audit_2026_12_01/historical_route_candidates_v1/5b6f4a6ada81a0a8af83e198a1ca375b47625ebd.lean` is the saved `BandBoxChecked.lean` body, Git blob `5b6f4a6ada81a0a8af83e198a1ca375b47625ebd`, from historical trees `a5a3f3e4ad76d79a747c6e4132e05eb93fc90414` and `f2c6adeaaf708901e43565a04f51a89367e8b9e2`. Its `bandRootsChecked` declaration is the `checkRoots 49 42 = true` `native_decide` theorem. The adjacent source blobs are `ChainBoxChecked.lean` (`6fde48e2874f9ee43dccee59921bdc6e42946891`) and `ChainBoxCompute.lean` (`092eae643a58f776dbe66aff4ed8125d0f9a4525`).

The source-level checker-to-real-domain declarations are `accept_sound`, `cover_sound`, `root_sound`, and `clearPoint_of_checked_cap` in the saved `ChainBoxChecked` source. The caller `outsideBelow17_of_checked_cap49` and the `GlobalTailAssembly.normalized_band_through51` branch (`g 6 ≤49`) consume the gate. Full source/provenance and acceptance status are recorded in `historical_cap49_gate_reconciliation_v1.md/.json`: no matching historical acceptance/axiom transcript or compiled object was found; no fresh replay was performed. The status remains unverified, not failed.

## Lower-order calls in the surviving GlobalScale separation route

`reports/n8_exhaustive_audit_2026_12_01/critical_path_GlobalScaleSeparation_028b723f_v1.lean`, SHA-256 `b3b2dbebfd12f3b9d6adbf49d0c4510d21d496e1ad93aab3fadfc388c4084127`:

Lines 45–61 (`clearAnyTime_of_last_gap`) use `NativeOrders.clear_seven` as the six-reading `NativeLRC` core under `7*g 5 ≤ g 6`, then return `ClearAnyTime g`.

Lines 63–83 (`appendPair`, `clearAnyTime_of_pair_gap`) use `NativeOrders.clear_six` as the five-reading core and apply it under `6*g 4 ≤ g 5`.

Lines 174–182 (`comparable_top_of_failure`) turn failure of `ClearAnyTime` into, among other facts, `g 5 < 6*g 4` and `g 6 < 7*g 5`, the strict opposites of the pair-gap and last-gap hypotheses. This is source-body evidence of lower-order reuse on the surviving strict-gap route.

`LonelyRunnerFresh/Fresh/NativeOrders.lean`, SHA-256 `98d0f86666c48cd6ebec6b3465fc2b759c1ce470f264c133c2bed2717506b400`, lines 45–53: `clear_six` delegates to `LRC.OrderSixN.existenceAtN_six`; `clear_seven` delegates to `LRC.OrderSevenN.existenceAtN_seven`. These call bodies preserve the respective `≤5` and `≤6` cardinality premises and weak thresholds `1/6` and `1/7`.
