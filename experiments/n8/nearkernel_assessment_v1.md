# Near-kernel packets: exact shapes and closure assessment (v1)

Session E-numbers: continues past E1021's P2 queue item. Date 2026-12-06.
Rules: 1 (mechanism description first), 13 (record search), 17/18 (no false integration claims), 22 (fix errors, keep mechanisms).

Primary sources read in full this session:

- Recovered route: `reports/n8_retrospective_2026_12_01/recovered_source/Fresh/GlobalTailAssembly.lean` (120 lines, read whole; byte-identical to `reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_05_zcode/capstone_check_v1/mirror/Fresh/GlobalTailAssembly.lean`).
- Dispatcher chain (capstone mirror, `lead_coordination_2026_12_05_zcode/capstone_check_v1/Fresh/` and `/mirror/Fresh/`): `TailResidualAssembly.lean` (199), `BufferedSectors.lean` (157), `SeparatedThreeSlow.lean` (76), `ExactFourReduction.lean` (92), `FiniteKernels.lean` (1–60 read: RowTable/evaluate/tableRows), `ThreeFast.lean` (530–560: normalized_three_fast_dispatch), `BandClearPoint.lean`.
- `critical_path_GlobalScaleSeparation_028b723f_v1.lean` (the recovered `Fresh.GlobalScaleSeparation`: ClearAnyTime, comparable_top_of_failure).
- Main tree: `Fresh/TailFastLadder.lean` (220, whole), `Fresh/NStarSixAssemble.lean` (114, whole), `Fresh/NStarFiveFinal.lean`, `Fresh/NStarFiveAssembly.lean` (map), `Fresh/NStarFiveW1Band.lean`, `Fresh/NStarSix{Pilot,TreeData,Base,Wide,Interior,Rotation}.lean` (headers), `Fresh/Framework.lean` (distInt, IsDmin, Isolation, LonelyRunnerEight), `Fresh/Cascade.lean` (exists_dmin, disparitySet_pos), `Fresh/Localisation.lean` (mem_disparitySet, isolatedAt_iff), `Fresh/TailFast.lean` (NStarAtMostOne OWED, tailFast_of_nstar).
- History: two paid kernel-plane files `historical_route_candidates_v1/9f8bb3c1…` (arithmetic second-difference) and `f5fc7e37…` (additive, incl. `additive_kernel_clear`).

---

## 1. The exact obligation shapes (verbatim)

### 1.1 `NearKernelType` — `Fresh.FiniteRelations`, defined in `BufferedSectors.lean:11`

```lean
def NearKernelType {n : ℕ} (N : ℕ) (E : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ A : RowTable n 4 N, ∃ w ∈ LinearMap.ker (evaluate (tableRows A)),
    ‖v-w‖ ≤ E ∧ (∀ i, 0 < w i) ∧
      Module.finrank ℝ (LinearMap.ker (evaluate (tableRows A))) = n-4
```

with (`FiniteKernels.lean`):

```lean
abbrev RowTable (n r bound : ℕ) := Fin r → Fin n → Fin (2*bound+1)
def tableRows {n r bound : ℕ} (A : RowTable n r bound) : Fin r → Fin n → ℤ :=
  fun i j => ((A i j).val : ℤ)-bound
noncomputable def evaluate {n r : ℕ} (rows : Fin r → Fin n → ℤ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) := (Matrix.mulVecLin (fun i j => (rows i j : ℝ)))
```

So `N` is the **entry bound** of a finite catalogue of 4-row integer tables; `E` is a **sup-norm** tube radius (`Fin n → ℝ` carries the Pi sup norm); the kernel has dimension exactly `n−4`: a **line** for n = 5, a **plane** for n = 6, and it contains a **positive** representative of the actual reading vector.

### 1.2 `ClearAnyTime` — `Fresh` (`GlobalScaleSeparation`, critical-path snapshot line 10)

```lean
def ClearAnyTime (g : Fin 7 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * t)
```

### 1.3 `SurvivingGlobalTail` and `ExactFourType` — recovered `GlobalTailAssembly.lean:58,80`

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

def ExactFourType (N : ℕ) (g : Fin 7 → ℝ) : Prop :=
  ∃ A : RowTable 7 4 N, g ∈ LinearMap.ker (evaluate (tableRows A)) ∧
    Module.finrank ℝ (LinearMap.range (evaluate (tableRows A))) = 4
```

(`BandClearPoint g` = `∃ s, 1 ≤ s ∧ s ≤ 15 ∧ (s ≤ 7 ∨ 9 ≤ s) ∧ ∀ i, (1/8) ≤ distInt (g i * (s/8))` — a first-two-window witness, mirror `BandClearPoint.lean:9`.)

### 1.4 The dispatcher — `Fresh.ChainBoxReplay.tail_clear_or_nearKernel_or_capped` (capstone `TailResidualAssembly.lean:88`)

```lean
theorem tail_clear_or_nearKernel_or_capped :
    ∃ (B K L : ℝ) (N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧ 0 < K ∧ 0 ≤ L ∧ 0 ≤ E₅ ∧ 0 ≤ E₆ ∧
      ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
        BandClearPoint g ∨
        FiniteRelations.NearKernelType N₅ E₅ (fun i : Fin 5 => g i.succ.succ) ∨
        FiniteRelations.NearKernelType N₆ E₆ (fun i : Fin 6 => g i.succ) ∨ (g 4 ≤ B ∧ g 4 ≤ K*g 3 ∧ g 3 ≤ L*g 2)
```

### 1.5 The assembly — `Fresh.ChainBoxReplay.classical_tail_obligations_suffice` (recovered `GlobalTailAssembly.lean:88`)

```lean
theorem classical_tail_obligations_suffice :
    ∃ (B : ℝ) (N N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧
      ((∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTail g →
          ExactFourType N g →
          NearKernelType N₅ E₅ (fun i : Fin 5 => g i.succ.succ) → ClearAnyTime g) →
       (∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTail g →
          ExactFourType N g →
          NearKernelType N₆ E₆ (fun i : Fin 6 => g i.succ) → ClearAnyTime g) →
       (∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTail g →
          ExactFourType N g → g 4 ≤ B → g 6 ≤ 27 * B → ClearAnyTime g) →
       LonelyRunnerEight)
```

### 1.6 What the parameters quantify, and what "closing" therefore means

**N, N₅, N₆, E₅, E₆, B are existential constants, fixed once before the `∀ g`.** The obligation is NOT ∀-over-parameters: `tail_clear_or_nearKernel_or_capped` supplies its own sextuple, and the assembly must prove the three implications *for that sextuple*. The constants trace to a definite chain:

```
normalized_dispatch_with_relative_gap (SeparatedThreeSlow:34)
  ← normalized_three_fast_dispatch (ThreeFast:538)
  ← normalized_four_fast_dispatch (PairedSlow)
  ← normalized_fast_dispatch (BufferedSectors:117)
  ← five_fast_window_types / six_fast_window_types (BufferedSectors:50,89)
  ← buffered_clear_or_finite_kernels (BufferedSectors:16)
  ← { buffered_clear_or_four_relations (BufferedFast:111)  — gives D, C
      four_rows_positive_kernel (FiniteKernels:169)        — gives B }
```

i.e. E₅, E₆ are explicit products `B·D`-shaped (a finite-catalogue kernel-correction bound times the near-relation bound from the harmonic bump analysis), and B (the capped branch's cap, later scaled by 27) is a max of explicit rate floors. So:

- **Closing packet P5** = proving, for the dispatcher's actual (N₅, E₅): every g with `pin + Monotone + SurvivingGlobalTail + ExactFourType N + NearKernelType N₅ E₅ (g2,…,g6)` has `ClearAnyTime g`. Same for P6 with (N₆, E₆) on (g1,…,g6).
- **A proof uniform in (N, E) is strictly too strong.** For E ≥ ‖v‖∞ the near-kernel hypothesis is nearly vacuous (any table with a positive kernel point qualifies, since w can be scaled down inside the same ray), so a uniform-in-E P5 would imply "every surviving exact-four g clears" — the entire residual, not a packet. Uniform lemmas are permitted as *intermediate* goals only where they stay true for the actual E.
- **Consequence (step zero): constant extraction.** The constants are defined but buried under five recovered modules. Extraction = re-stating a corollary of the chain with the numerals/expressions for N₅, E₅, N₆, E₆, B explicit. Without it, no closure proof can quantify how far the tube reaches, and the quantitative stability step (component 5 below) is unformulable.
- The 5-branch vector is (g2,…,g6) — the five readings above g1; the 6-branch vector is (g1,…,g6). Both concern the **top/fast side** of the sorted normalized vector; the pin g0 = 1 and (for P5) g1 sit outside the tube and are constrained only by monotone, SurvivingGlobalTail, and the full-vector ExactFourType.

### 1.7 Missing imports of the recovered route (honest list)

`Fresh.GlobalTailAssembly` imports `Fresh.TailResidualAssembly`, `Fresh.GlobalScaleSeparation`, `Fresh.ExactFourReduction`. **None of these three, nor their route-specific dependencies, exist as source files in the main `LonelyRunnerFresh/Fresh/` tree.** Textual copies exist under `reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_05_zcode/capstone_check_v1/{Fresh,mirror}/Fresh/` and (7 files) under `reports/n8_retrospective_2026_12_01/recovered_source/Fresh/`.

Computed transitive closure of `Fresh.GlobalTailAssembly` from the mirror: **749 modules; 688 present in main Fresh by filename; 61 missing**:

> BandBoxChecked, BandClearPoint, BufferedFast, BufferedSectors, CappedTail96, CappedTailCriterion, CascadeAnchor, CascadeBlockGaps, CascadeRejection, ChainBoxChecked, ChainBoxCompute, CircuitProjection, ExactFourReduction, FibreMargin, FibreTest, FiniteKernels, FiniteRelations, FourCircleComplete, FourCircleGeometry, GlobalScaleSeparation, GlobalTailAssembly, HarmonicArcs, HarmonicDBM, HarmonicFrontier, HarmonicFrontierChecked, HarmonicFrontierVerified, HarmonicLift, HarmonicPhase, HarmonicSlow, LinkedBlockerGrid, LowRankFibres, MixedBlockerProgression, PairedLinkedGrid, PairedSlow, PhaseFibres, ProjectedTest, RankFour, RankFourTransfer, RankLadder, RationalAnnihilator, RelativeFastWindow, SeparatedThreeSlow, SmallCircuits, StrictPrefixReplacement, TailBlockSplit, TailCap51Dispatch, TailCommonLap, TailFivePrefix108Replay, TailFivePrefix96Replay, TailFourPrefix47Replay, TailPrefix112, TailPrefix112Replay, TailPrefixCompute, TailPrefixWidth, TailResidualAssembly, TailStructuralReduction, ThreeFast, TorusAverage, TorusPolynomial, UniformHarmonicMargin, WindowObstruction.

None of the 61 has an `.olean` in `LonelyRunnerFresh/build/Fresh/` (checked; only `TailStrip49Cover.olean` from the wider route list is compiled there). The capstone replay attempt (`run1/run2.driver.log`) reached **PASS 0/69** in run1 (all olean-resolution failures) and stalled at 9 modules in run2. **Status: the recovered route's text is present and self-consistent, but it has never been replayed against the kernel in this tree.** The definitions in §1 are quoted from that text; their `#print axioms` status here is unverified. Everything in the main tree that the packets' downstream needs (Cascade, Localisation, Framework.distInt/IsDmin/Isolation/LonelyRunnerEight, TailFastLadder, NStarFive/NStarSix files, TailStrip49 family) IS present and compiled.

---

## 2. Mapping table: packet components vs landed assets

Decomposition of packet P5 (P6 identical with kernel dim 2 and one more coordinate):

| # | Component | Landed asset (status) | Gap |
|---|---|---|---|
| 0 | Slow-base clearance: any 4-set `{1, g1, g2, g3}` at 1/5 in W₀∪W₁ | `NStarFiveFinal.nStarK_five : NStarK 5` — LANDED, sorry-free, 87 NStarFive files | none |
| 0b | Level-6 clearance of `{1, g1, g2, g3, g4}` at 1/6 | `NStarSixAssemble.nStarK_six_full` from exactly three named hypotheses (`hfi` 4-var strip pieces, `hmid`/`hct` cluster-band trees) — structure LANDED, data slots OWED | discharge of the three slots (generated-tree work, level-6 campaign) |
| 1 | Ladder insertion of a separated top | `TailFastLadder.cell_step` (1/k → 1/(k+1)), `nStarK_succ_fast` — LANDED | none; but SurvivingGlobalTail *blocks* it at levels 6→7 (`g5 < 6·g4`) and 7→8 (`g6 < 7·g5`); 5→6 (`g4 > 5·g3`) is NOT blocked by `g4 < (25/3)·g3` |
| 2 | Bridge: ladder conclusion → packet conclusion | **nothing** | trivial lemma, never stated: `ClearInRange k S → k ≤ 8 → ∃ t > 0, ∀ s ∈ S, 1/8 ≤ distInt (s·t)`. Landed now in `Fresh/NearKernelPilot.lean` (`clearInRange_anyTime`, `clearInRange_imp_clearAnyTime`) |
| 3 | Near-kernel structure extraction: `NearKernelType N E v` → positive primitive integer direction u, λ > 0, ‖v − λ·u‖∞ ≤ E | `FiniteKernels.tableRows_surj` (row encoding) only | lemma-sized linear algebra (rational point on the 1-dim integer kernel; Cramer). NOT landed |
| 4 | Exact-kernel clearance of the catalogue lines/planes | **Two paid models only**: `additive_kernel_clear` (f5fc7e37: exact 4-row kernel + pin + monotone ⟹ BandClearPoint) and the arithmetic second-difference plane (9f8bb3c1, `arithmeticPlane_clear` + `arithmeticPlane_exact_four : ExactFourType 2 …`) | **the real remaining mathematics**: classification + clearance of the general N₅/N₆ catalogue kernels under SurvivingGlobalTail's ratio bounds; the two paid planes are ExactFourType witnesses on the *full* 7-vector, not catalogue members of the top-5/top-6 families |
| 5 | Stability transfer: clearance on the kernel line/plane ⟹ clearance of the E-tube point v | Feeders exist: `BufferedSectors.nearby_slow` (distInt Lipschitz: |distInt(s·a) − distInt(t·a)| ≤ a·|s−t|), `FiniteRelations.uniform_kernel_correction` (‖v−w‖ ≤ C·‖A v‖) | quantitative, depends on the extracted E₅ vs the margin×time-window of the line's periodic clearance set. NEW; size depends on E₅'s actual value |
| 6 | ExactFourType × near-kernel interaction (rank counting on the shared coordinates 2–6) | `ExactFourReduction.positive_clear_or_exact_four_kernel 7` (dispatch side, paid) | lemma-sized linear algebra; determines the joint determined-configuration (1, g1⁰, λ⁰u) that the exact relations force |
| 7 | Failure → SurvivingGlobalTail | `GlobalScaleSeparation.comparable_top_of_failure` + `TailStrip49` band/cap theorems — paid *in recovered text*; TailStrip49 family compiled in main tree | replay of GlobalScaleSeparation into main tree |
| 8 | Sufficiency assembly | `classical_tail_obligations_suffice` — paid text, never replayed in-tree | replay; its `classical_of_normalized_anyTime` part uses ONLY main-tree Cascade/Localisation (interfaces verified this session: `Cascade.exists_dmin`, `Cascade.disparitySet_pos`, `Localisation.mem_disparitySet`, `Localisation.isolatedAt_iff`, `Framework.Isolation = ∃ t, 0 < t ∧ IsolatedAt v k t`) — replayed in `Fresh/NearKernelPilot.lean` as `packet_suffices` with the missing-module inputs turned into named hypothesis slots |

### The ClearInRange ↔ NearKernelType relation (task step 2, answered)

`ClearInRange k S := ∃ θ, InRangeK k θ ∧ ∀ s ∈ S, 1/k ≤ distInt (s·θ)` with `InRangeK k θ := θ ∈ [1/k, (k−1)/k] ∪ [1+1/k, 2−1/k]`. For every ladder level k ∈ {5,6,7} (indeed any 1 ≤ k ≤ 8): θ ≥ 1/k ≥ 1/8 > 0, so **`ClearInRange k S` already implies the any-time 1/8-clearance of the set S** — the window restriction and the coarser threshold both drop, in the right direction. Hence the packet conclusion `ClearAnyTime g` is *implied by* `ClearInRange 8 {g 0, …, g 6}`, and every level-≤8 ladder conclusion feeds it. The NStar ladder's per-level slow part is exactly the packet's shape at threshold 1/k for k = 5 (`NStarK 5`, landed) and k = 6 (conditional); the packets themselves are the residue where the fast-top insertion step is *blocked by the comparability inequalities* — `g5 < 6·g4` and `g6 < 7·g5` kill the last two insertions, which is v3's NStar correction made precise: **`NStarK 6` completion does not close the comparable residual through `nStarK_succ_fast`/`tailFast_of_nstar`; the residual is the clustered top two readings, and its closure must come from kernel geometry (components 3–6), not separation.** Where the ladder still applies inside the packets: `g4 < (25/3)·g3` does NOT preclude `g4 > 5·g3`, so the level-5→6 insertion may fire; the packets can assume `ClearInRange 6` of the five smallest readings (once the NStar6 slots are discharged) and owe only the clustered top.

---

## 3. Size estimates

| Component | Size | Notes |
|---|---|---|
| Bridge lemma (2) | lemma (trivial) | landed this session |
| Sufficiency replay (8, normalized-anyTime part) | lemma | replayed this session against main-tree Cascade/Localisation |
| Constant extraction (§1.6) | campaign-lite | re-state 4 recovered modules' corollaries with explicit constants; no new math, but touches 61-module missing closure — needs the route replayed or the 4 files ported |
| Line-reduction (3) | lemma | Cramer over ℚ on a 1-dim integer kernel; Mathlib has the pieces; moderate elaboration risk |
| ExactFourType × near-kernel rank interaction (6) | lemma | rank of concatenated row systems on coords 2–6 |
| Stability transfer (5) | lemma-to-new-math | if E₅ is small vs the line's minimal-margin×period, a clean quantitative lemma; if not, becomes real new math. Unformulable until (extraction) |
| Catalogue kernel classification + clearance (4) | **new-math** | the genuine remaining mathematics: what positive rank-4 null-lines/planes of bounded integer tables, under the SurvivingGlobalTail ratio bounds and the exact-four join, fail to clear; two families (arithmetic, additive) paid as models |
| NStar6 data slots (0b) | campaign | separate queue item (NStar6 trees); supports the packets by handing them `ClearInRange 6` of the five smallest readings |
| NStar7-interior alternative route | campaign | v3 lists as optional; NOT required for the packets |

## 4. Dependency order

1. Route replay / port of the 4 dispatcher-chain files (or pilot-side local copies) — *ground truth for the constants*.
2. Bridge lemma + sufficiency replay (landed, this session).
3. Constant extraction (needs 1) — fixes N₅, E₅, N₆, E₆, B as numerals.
4. Line-reduction lemma (3), independent of 1.
5. ExactFourType × near-kernel rank interaction (6), independent of 1.
6. Stability transfer (5), needs 3 (E's value) and 4.
7. Catalogue classification + clearance (4), needs 4 (direction extraction) and SurvivingGlobalTail's ratio bounds; feeds 6.
8. Final assembly replay (needs 1, 7).

Critical path: 1 → 3 → 5/6/7 → 8. The mathematical core is 7; everything else is linear algebra, bookkeeping, or replay.

## 5. Most tractable first gap

**The bridge lemma (component 2) + the sufficiency replay with named slots (component 8's main-tree-provable part)** — landed this session as `Fresh/NearKernelPilot.lean`:

- `clearInRange_anyTime (k : ℝ) (S : Finset ℝ) (hk : 1 ≤ k) (hk8 : k ≤ 8) (h : ClearInRange k S) : ∃ t, 0 < t ∧ ∀ s ∈ S, (1/8:ℝ) ≤ distInt (s * t)` — witness θ from `ClearInRange`, positivity and the threshold from `InRangeK`'s lower bound `1/k` and `k ≤ 8`.
- `clearInRange_imp_clearAnyTime` — vector form for `g : Fin 7 → ℝ` via the image set (the exact `ClearAnyTime` conclusion shape of the packets).
- Local verbatim copies of the recovered-route definitions (`NearKernelPilot.RowTable/Table` etc., `nearKernelTypeLoc`, `exactFourTypeLoc`, `survivingGlobalTailLoc`, `clearAnyTimeLoc`) as **named data slots**, each marked with its recovered source line, until the route replays in-tree.
- `packet_suffices` — the recovered `classical_tail_obligations_suffice`'s proof skeleton replayed against main-tree `Fresh.Cascade`/`Fresh.Localisation` (`exists_dmin`, `disparitySet_pos`, `mem_disparitySet`, `isolatedAt_iff` — statements verified identical), with the four missing-module inputs (`comparable_top_of_failure`, `positive_clear_or_exact_four_kernel`, and the two packet implications) as explicit named hypotheses. This is the first in-tree, kernel-checked statement of the packet programme's sufficiency direction.

Next-gap candidates in order: line-reduction lemma (self-contained linear algebra; can also be piloted against local copies), then constant extraction once the route replays.
