import Fresh.TailResidualAssembly
import Fresh.GlobalScaleSeparation
import Fresh.ExactFourReduction

namespace Fresh.ChainBoxReplay

open Fresh Fresh.BandNoCarve Fresh.FilterAssembly Fresh.FiniteRelations

private theorem anyTime_of_band {g : Fin 7 → ℝ} (clear : BandClearPoint g) :
    ClearAnyTime g := by
  obtain ⟨R, low, _, _, good⟩ := clear
  exact ⟨R/8, by linarith, good⟩

/-- The proved bounded part, expressed directly in the normalized
coordinates used by the tail dispatcher. -/
theorem normalized_band_through51 {g : Fin 7 → ℝ} (pin : g 0 = 1)
    (ordered : Monotone g) (cap : g 6 ≤ 51) : BandClearPoint g := by
  have lower (i : Fin 7) : 1 ≤ g i := pin ▸ ordered (Fin.zero_le i)
  have upper (i : Fin 7) : g i ≤ g 6 := ordered (Fin.le_last i)
  by_cases h49 : g 6 ≤ 49
  · exact clearPoint_of_checked_cap (by decide) bandRootsChecked g pin ordered
      (fun i => ⟨lower i, (upper i).trans h49⟩)
  · exact TailStrip49.tailStrip49_clearPoint g (fun i => ⟨lower i, (upper i).trans cap⟩)
      ⟨0, pin⟩ ⟨6, le_of_lt (lt_of_not_ge h49)⟩

private theorem classical_of_normalized_anyTime
    (clear : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → ClearAnyTime g) :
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
  refine ⟨t/m, div_pos ht hm0, (Localisation.isolatedAt_iff v j _).mpr ?_⟩
  intro d hd
  obtain ⟨l, hl, rfl⟩ := Localisation.mem_disparitySet.mp hd
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hl
  have h := witness (p.symm b)
  simpa [g, r, div_mul_eq_mul_div, mul_div_assoc] using h

/-- Every unresolved arrangement lies above the checked band, in the
comparable-rate range. The absence of a window witness retains all
previous first- and second-window exclusions. -/
structure SurvivingGlobalTail (g : Fin 7 → ℝ) : Prop where
  noBand : ¬ BandClearPoint g
  aboveBand : 51 < g 6
  sixthLarge : 17 < g 5
  threeComparable : g 4 < (25 / 3 : ℝ) * g 3
  twoComparable : g 5 < 6 * g 4
  lastComparable : g 6 < 7 * g 5
  topComparable : g 6 < 27 * g 4
  fourthComparable : g 6 < 75 * g 3

theorem survivingGlobalTail_of_failure {g : Fin 7 → ℝ} (pin : g 0 = 1)
    (ordered : Monotone g) (failure : ¬ ClearAnyTime g) : SurvivingGlobalTail g := by
  have positive (i : Fin 7) : 0 < g i :=
    zero_lt_one.trans_le (pin ▸ ordered (Fin.zero_le i))
  have noBand : ¬ BandClearPoint g := fun h => failure (anyTime_of_band h)
  have fast : 51 < g 6 := lt_of_not_ge fun cap => noBand (normalized_band_through51 pin ordered cap)
  have slow : 17 < g 5 := lt_of_not_ge fun cap =>
    noBand (TailStrip49.bandClearPoint_of_slow_cap17 pin ordered cap (by linarith))
  obtain ⟨a,b,c,d,e⟩ := comparable_top_of_failure positive ordered failure
  exact ⟨noBand,fast,slow,a,b,c,d,e⟩

/-- A normalized input belongs to one of the finite exact rank-four kernels. -/
def ExactFourType (N : ℕ) (g : Fin 7 → ℝ) : Prop :=
  ∃ A : RowTable 7 4 N, g ∈ LinearMap.ker (evaluate (tableRows A)) ∧
    Module.finrank ℝ (LinearMap.range (evaluate (tableRows A))) = 4

/-- Combine the exact rank reduction with the original window dispatcher.
The capped alternative requires bounded coverage through 27 times the
dispatch cap. The two kernel alternatives need only cover inputs that
also lie in an exact rank-four kernel. -/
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
       LonelyRunnerEight) := by
  obtain ⟨B,K,L,N₅,N₆,E₅,E₆,hB,_,_,_,_,dispatch⟩ := tail_clear_or_nearKernel_or_capped
  obtain ⟨N, exactDispatch⟩ := positive_clear_or_exact_four_kernel 7
  refine ⟨B,N,N₅,N₆,E₅,E₆,hB,fun line plane bounded => ?_⟩
  apply classical_of_normalized_anyTime
  intro g pin ordered
  by_contra failed
  have h := survivingGlobalTail_of_failure pin ordered failed
  have positive (i : Fin 7) : 0 < g i :=
    zero_lt_one.trans_le (pin ▸ ordered (Fin.zero_le i))
  rcases exactDispatch g positive with ⟨t,ht,strict⟩ | hexact
  · exact failed ⟨t,ht,fun i => (strict i).le⟩
  rcases dispatch g pin ordered with clear | hl | hp | hc
  · exact h.noBand clear
  · exact failed (line g pin ordered h hexact hl)
  · exact failed (plane g pin ordered h hexact hp)
  · exact failed (bounded g pin ordered h hexact hc.1
      (h.topComparable.le.trans (mul_le_mul_of_nonneg_left hc.1 (by norm_num))))

#print axioms survivingGlobalTail_of_failure
#print axioms classical_tail_obligations_suffice

end Fresh.ChainBoxReplay
