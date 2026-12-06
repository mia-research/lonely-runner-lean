import Mathlib
import Fresh.TailFastLadder
import Fresh.Cascade
import Fresh.Localisation

/-!
# Near-kernel packet pilot (2026-12-06)

New file; nothing existing is edited.  Companion to
`experiments/n8/nearkernel_assessment_v1.md` (E-numbers continue past E1021, P2 queue item).

The recovered route `Fresh.ChainBoxReplay.classical_tail_obligations_suffice`
(`reports/n8_retrospective_2026_12_01/recovered_source/Fresh/GlobalTailAssembly.lean`,
via `tail_clear_or_nearKernel_or_capped` in the recovered `TailResidualAssembly`) reduces
`LonelyRunnerEight` to two **near-kernel packets** (`NearKernelType N₅ E₅ (g 2, …, g 6)` and
`NearKernelType N₆ E₆ (g 1, …, g 6)` for the dispatcher's own existential constants) plus a
capped-comparable branch.  That route's 61-module import closure is not present in this tree
and has never been replayed against the kernel here.

This pilot lands, against the *main tree only*, the two pieces of the packet programme that
are already checkable:

1. **The ladder bridge.**  Every ladder conclusion `ClearInRange k S` with `1 ≤ k ≤ 8`
   already is an any-time `1/8`-clearance of the set `S` (threshold and window both drop in
   the right direction).  This is the formal relation between the NStar ladder's per-level
   statements and the packets' `ClearAnyTime` conclusion; previously only prose.
2. **The sufficiency skeleton with named slots.**  `packet_suffices` replays the recovered
   assembly's normalization/cascade argument (`classical_of_normalized_anyTime`) using only
   main-tree `Fresh.Cascade` / `Fresh.Localisation`, with the recovered route's
   missing-module inputs turned into explicit named hypothesis slots:
   * `surviving` — the recovered `survivingGlobalTail_of_failure` (feeders: the two band
     theorems of the missing `GlobalScaleSeparation` + main-tree `TailStrip49`);
   * `exactFourDispatch` — the recovered `ExactFourReduction.positive_clear_or_exact_four_kernel 7`;
   * `dispatch` — the recovered `tail_clear_or_nearKernel_or_capped`;
   * `packetFive` / `packetSix` / `capped` — the three obligations, uniform in the constants
     (stronger than the fixed-constant instances the actual route needs, so they close the
     route a fortiori).

The local definitions below (`BandClearPointLoc`, `ClearAnyTimeLoc`, `RowTableLoc`,
`tableRowsLoc`, `evaluateLoc`, `NearKernelTypeLoc`, `ExactFourTypeLoc`,
`SurvivingGlobalTailLoc`) are verbatim copies of the recovered-route definitions, each
marked with its source line; they are named data slots until the route replays in-tree.

* `clearInRange_anyTime`, `clearInRange_imp_clearAnyTime`, `packet_suffices` [L].
-/

open Classical

namespace Fresh.NearKernelPilot

open Fresh Fresh.TailFastLadder Fresh.Cascade Fresh.Localisation

/-! ## Named data slots: verbatim copies of the recovered-route definitions -/

/-- Verbatim copy of `Fresh.BandNoCarve.BandClearPoint` (recovered `BandClearPoint.lean:9`). -/
-- STANDING: DEFINITION (slot)
def BandClearPointLoc (g : Fin 7 → ℝ) : Prop :=
  ∃ s : ℝ, 1 ≤ s ∧ s ≤ 15 ∧ (s ≤ 7 ∨ 9 ≤ s) ∧
    ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * (s / 8))

/-- Verbatim copy of `Fresh.GlobalScaleSeparation.ClearAnyTime`
(critical-path snapshot `critical_path_GlobalScaleSeparation_028b723f_v1.lean:10`). -/
-- STANDING: DEFINITION (slot)
def ClearAnyTimeLoc (g : Fin 7 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * t)

/-- Verbatim copy of `Fresh.FiniteRelations.RowTable` = `RowTable`
(recovered `FiniteKernels.lean:48`; the main tree's `Fresh` namespace has no copy). -/
abbrev RowTableLoc (n r bound : ℕ) := Fin r → Fin n → Fin (2 * bound + 1)

/-- Verbatim copy of `Fresh.FiniteRelations.tableRows` (`FiniteKernels.lean:49`). -/
def tableRowsLoc {n r bound : ℕ} (A : RowTableLoc n r bound) : Fin r → Fin n → ℤ :=
  fun i j => ((A i j).val : ℤ) - bound

/-- Verbatim copy of `Fresh.FiniteRelations.evaluate` (`FiniteKernels.lean:10`). -/
noncomputable def evaluateLoc {n r : ℕ} (rows : Fin r → Fin n → ℤ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  (Matrix.mulVecLin fun i j => (rows i j : ℝ))

/-- Verbatim copy of `Fresh.FiniteRelations.NearKernelType`
(recovered `BufferedSectors.lean:11`).  `N` is the entry bound of the finite table catalogue,
`E` the sup-norm tube radius; the kernel has dimension `n - 4` (a line for `n = 5`, a plane
for `n = 6`) and contains a positive representative of the actual reading vector. -/
-- STANDING: DEFINITION (slot)
def NearKernelTypeLoc {n : ℕ} (N : ℕ) (E : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ A : RowTableLoc n 4 N, ∃ w ∈ LinearMap.ker (evaluateLoc (tableRowsLoc A)),
    ‖v - w‖ ≤ E ∧ (∀ i, 0 < w i) ∧
      Module.finrank ℝ (LinearMap.ker (evaluateLoc (tableRowsLoc A))) = n - 4

/-- Verbatim copy of `Fresh.ChainBoxReplay.ExactFourType`
(recovered `GlobalTailAssembly.lean:80`). -/
-- STANDING: DEFINITION (slot)
def ExactFourTypeLoc (N : ℕ) (g : Fin 7 → ℝ) : Prop :=
  ∃ A : RowTableLoc 7 4 N, g ∈ LinearMap.ker (evaluateLoc (tableRowsLoc A)) ∧
    Module.finrank ℝ (LinearMap.range (evaluateLoc (tableRowsLoc A))) = 4

/-- Verbatim copy of `Fresh.ChainBoxReplay.SurvivingGlobalTail`
(recovered `GlobalTailAssembly.lean:58`). -/
-- STANDING: DEFINITION (slot)
structure SurvivingGlobalTailLoc (g : Fin 7 → ℝ) : Prop where
  noBand : ¬ BandClearPointLoc g
  aboveBand : 51 < g 6
  sixthLarge : 17 < g 5
  threeComparable : g 4 < (25 / 3 : ℝ) * g 3
  twoComparable : g 5 < 6 * g 4
  lastComparable : g 6 < 7 * g 5
  topComparable : g 6 < 27 * g 4
  fourthComparable : g 6 < 75 * g 3

/-! ## The ladder bridge (proved; the packets' conclusion is implied by every ladder level) -/

/-- Every `ClearInRange k` conclusion of the NStar ladder, at any level `1 ≤ k ≤ 8`, is an
any-time `1/8`-clearance of the reading set: the window restriction and the threshold both
drop in the right direction. -/
-- STANDING: DEFINITION (proved lemma)
theorem clearInRange_anyTime {k : ℝ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) {S : Finset ℝ}
    (h : ClearInRange k S) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ S, (1 / 8 : ℝ) ≤ distInt (s * t) := by
  obtain ⟨θ, hθ, hclr⟩ := h
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1pos : (0 : ℝ) < 1 / k := div_pos zero_lt_one hkpos
  have hθlo : 1 / k ≤ θ := by
    rcases hθ with ⟨a, _⟩ | ⟨a, _⟩
    · exact a
    · exact le_trans (le_add_of_nonneg_left zero_le_one) a
  have hθpos : 0 < θ := lt_of_lt_of_le hk1pos hθlo
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hthr : (1 / 8 : ℝ) ≤ 1 / k := by
    simpa using (inv_le_inv₀ h8 hkpos).mpr hk8
  exact ⟨θ, hθpos, fun s hs => hthr.trans (hclr s hs)⟩

/-- The packets' conclusion shape: a cleared reading set of the sorted normalized vector is
an any-time clearance of the vector. -/
-- STANDING: DEFINITION (proved lemma)
theorem clearInRange_imp_clearAnyTime (g : Fin 7 → ℝ) {k : ℝ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {S : Finset ℝ} (hmem : ∀ i, g i ∈ S) (h : ClearInRange k S) : ClearAnyTimeLoc g := by
  obtain ⟨t, ht, hclr⟩ := clearInRange_anyTime hk1 hk8 h
  exact ⟨t, ht, fun i => hclr (g i) (hmem i)⟩

/-! ## The normalization replay (proved against main-tree Cascade/Localisation) -/

/-- Verbatim replay of the recovered `anyTime_of_band` (`GlobalTailAssembly.lean:9`):
a band witness is an any-time witness at the scaled time. -/
private theorem anyTime_of_bandLoc {g : Fin 7 → ℝ} (clear : BandClearPointLoc g) :
    ClearAnyTimeLoc g := by
  obtain ⟨R, low, _, _, good⟩ := clear
  exact ⟨R / 8, by linarith, good⟩

/-- Verbatim replay of the recovered `classical_of_normalized_anyTime`
(`GlobalTailAssembly.lean:26`), with `comparable_top_of_failure`'s output not needed here:
any-time clearance of every pinned monotone normalized vector implies the classical
statement.  Uses only main-tree `Fresh.Cascade` and `Fresh.Localisation`. -/
private theorem classical_of_normalized_anyTime
    (clear : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → ClearAnyTimeLoc g) :
    LonelyRunnerEight := by
  intro v hv j
  obtain ⟨m, hm⟩ := Cascade.exists_dmin (v := v) j
  have hm0 := Cascade.disparitySet_pos hv j m hm.1
  let r (i : Fin 7) := |v (j.succAbove i) - v j| / m
  let p := Tuple.sort r
  let g := r ∘ p
  have ordered : Monotone g := Tuple.monotone_sort r
  have lower (i : Fin 7) : 1 ≤ r i := by
    have hmem : |v (j.succAbove i) - v j| ∈ disparitySet v j :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩)
    exact (le_div_iff₀ hm0).mpr (by simpa using hm.2 hmem)
  obtain ⟨i, hi, he⟩ := Localisation.mem_disparitySet.mp hm.1
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  have ha : r a = 1 := by simp [r, he, hm0.ne']
  have hp : g (p.symm a) = 1 := by simpa [g] using ha
  have pin : g 0 = 1 :=
    le_antisymm (hp ▸ ordered (Fin.zero_le (p.symm a))) (lower (p 0))
  obtain ⟨t, ht, witness⟩ := clear g pin ordered
  refine ⟨t / m, div_pos ht hm0, (Localisation.isolatedAt_iff v j _).mpr ?_⟩
  intro d hd
  obtain ⟨l, hl, rfl⟩ := Localisation.mem_disparitySet.mp hd
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hl
  have h := witness (p.symm b)
  simpa [g, r, div_mul_eq_mul_div, mul_div_assoc] using h

/-! ## The sufficiency skeleton (proved; the packets and their feeders are named slots) -/

/-- The recovered route's sufficiency, replayed with named slots.  Each slot names a
recovered-route theorem not present in this tree; the three obligation slots are uniform in
their constants, which is stronger than the fixed-constant instances the actual dispatcher
delivers, so their discharge closes the actual route a fortiori.

Slots:
* `surviving` = recovered `survivingGlobalTail_of_failure` (`GlobalTailAssembly.lean:68`);
  feeders: `GlobalScaleSeparation` band theorems (missing module) + main-tree `TailStrip49`.
* `exactFourDispatch` = recovered `positive_clear_or_exact_four_kernel 7`
  (`ExactFourReduction.lean:10`, missing module).
* `dispatch` = recovered `tail_clear_or_nearKernel_or_capped` (capstone
  `TailResidualAssembly.lean:88`, missing module), restated over the local definitions.
* `packetFive` / `packetSix` / `capped` = the three obligations (the packets proper;
  unproved — this is the programme's remaining mathematics, see the assessment §3). -/
-- STANDING: DEFINITION (proved lemma over slots)
theorem packet_suffices
    (surviving : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → ¬ ClearAnyTimeLoc g →
      SurvivingGlobalTailLoc g)
    (exactFourDispatch : ∃ N : ℕ, ∀ v : Fin 7 → ℝ, (∀ i, 0 < v i) →
      (∃ t : ℝ, 0 < t ∧ ∀ i, (1 / 8 : ℝ) < distInt (v i * t)) ∨ ExactFourTypeLoc N v)
    (dispatch : ∃ (B : ℝ) (N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧ 0 ≤ E₅ ∧ 0 ≤ E₆ ∧
      ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
        BandClearPointLoc g ∨
        NearKernelTypeLoc N₅ E₅ (fun i : Fin 5 => g i.succ.succ) ∨
        NearKernelTypeLoc N₆ E₆ (fun i : Fin 6 => g i.succ) ∨ (g 4 ≤ B ∧ g 6 ≤ 27 * B))
    (packetFive : ∀ (N₅ : ℕ) (E₅ : ℝ), ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
      SurvivingGlobalTailLoc g → ∀ N : ℕ, ExactFourTypeLoc N g →
        NearKernelTypeLoc N₅ E₅ (fun i : Fin 5 => g i.succ.succ) → ClearAnyTimeLoc g)
    (packetSix : ∀ (N₆ : ℕ) (E₆ : ℝ), ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
      SurvivingGlobalTailLoc g → ∀ N : ℕ, ExactFourTypeLoc N g →
        NearKernelTypeLoc N₆ E₆ (fun i : Fin 6 => g i.succ) → ClearAnyTimeLoc g)
    (capped : ∀ B : ℝ, ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
      SurvivingGlobalTailLoc g → ∀ N : ℕ, ExactFourTypeLoc N g → g 4 ≤ B → g 6 ≤ 27 * B →
        ClearAnyTimeLoc g) :
    ∃ (B : ℝ) (N N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧
      ((∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTailLoc g →
          ExactFourTypeLoc N g →
          NearKernelTypeLoc N₅ E₅ (fun i : Fin 5 => g i.succ.succ) → ClearAnyTimeLoc g) →
       (∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTailLoc g →
          ExactFourTypeLoc N g →
          NearKernelTypeLoc N₆ E₆ (fun i : Fin 6 => g i.succ) → ClearAnyTimeLoc g) →
       (∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → SurvivingGlobalTailLoc g →
          ExactFourTypeLoc N g → g 4 ≤ B → g 6 ≤ 27 * B → ClearAnyTimeLoc g) →
       LonelyRunnerEight) := by
  obtain ⟨B, N₅, N₆, E₅, E₆, hB, hE₅, hE₆, hdisp⟩ := dispatch
  obtain ⟨N, hN⟩ := exactFourDispatch
  have hLRE : LonelyRunnerEight := by
    apply classical_of_normalized_anyTime
    intro g pin ordered
    by_contra failed
    have hs := surviving g pin ordered failed
    have positive (i : Fin 7) : 0 < g i :=
      zero_lt_one.trans_le (pin ▸ ordered (Fin.zero_le i))
    rcases hN g positive with ⟨t, ht, strict⟩ | hexact
    · exact failed ⟨t, ht, fun i => (strict i).le⟩
    rcases hdisp g pin ordered with hband | hl | hp | hc
    · exact failed (anyTime_of_bandLoc hband)
    · exact failed (packetFive N₅ E₅ g pin ordered hs N hexact hl)
    · exact failed (packetSix N₆ E₆ g pin ordered hs N hexact hp)
    · exact failed (capped B g pin ordered hs N hexact hc.1
        (hs.topComparable.le.trans (mul_le_mul_of_nonneg_left hc.1 (by norm_num))))
  refine ⟨B, N, N₅, N₆, E₅, E₆, hB, fun _ _ _ => hLRE⟩

#print axioms clearInRange_anyTime
#print axioms clearInRange_imp_clearAnyTime
#print axioms packet_suffices

end Fresh.NearKernelPilot
