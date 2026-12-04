import Fresh.BandBoxChecked
import Fresh.TailCap51Dispatch
import Fresh.SeparatedThreeSlow
import Fresh.TailPrefix112
import Fresh.CappedTail96

namespace Fresh.ChainBoxReplay

open Fresh Fresh.FilterAssembly Fresh.BandNoCarve

/-- The remaining normalized tail after the retained-width append theorems. -/
def TailResidual (region : (Fin 7 → ℝ) → Prop := fun _ => True) : Prop :=
  ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 51 < g 6 → 17 < g 5 →
    (g 4 ≤ 17 → g 5 < 40) →
    (g 3 ≤ 17 → 1/6 < 8/g 5 + 2/g 4) →
    (g 4 ≤ 47 → 1/25 < 2/g 5 + 4/g 6) →
    (128 ≤ g 6 → 26 < g 4 ∧ 51 < g 5) →
    (2048 ≤ g 6 → 47 < g 3 ∧ 96 < g 4 ∧ 112 < g 5) →
    (12320 ≤ g 6 → 108 < g 4) →
    region g → BandClearPoint g

/-- The bounded replay and the checked append ranges suffice everywhere outside
`TailResidual`. -/
theorem filterAssembly_of_tail_residual (residual : TailResidual) : LonelyRunnerEight := by
  apply filterAssembly_of_tail_above51
  intro v hv j m hm hex
  let readings (i : Fin 7) := |v (j.succAbove i) - v j| / m
  let σ := Tuple.sort readings
  let g := readings ∘ σ
  have ordered : Monotone g := Tuple.monotone_sort readings
  have himage : Finset.image g Finset.univ =
      Finset.image (fun d => d / m) (disparitySet v j) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩), rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
      exact ⟨σ.symm i, by simp [g, readings]⟩
  have hm0 := Cascade.disparitySet_pos hv j m hm.1
  have lower (i : Fin 7) : 1 ≤ g i := by
    have mem : g i ∈ Finset.image (fun d => d / m) (disparitySet v j) := by
      rw [← himage]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨d, hd, eq⟩ := Finset.mem_image.mp mem
    rw [← eq]
    exact (le_div_iff₀ hm0).mpr (by simpa using hm.2 hd)
  have pin : g 0 = 1 := by
    obtain ⟨i, hi⟩ := FilterAssemblyPerBoxV2.pin_of_cover hv hm himage
    exact le_antisymm ((ordered (Fin.zero_le i)).trans hi.le) (lower 0)
  have fast : 51 < g 6 := by
    obtain ⟨d, hd, hfast⟩ := hex
    have mem : d / m ∈ Finset.image g Finset.univ := by
      rw [himage]
      exact Finset.mem_image_of_mem _ hd
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp mem
    have above : 51 < g i := eq ▸ (lt_div_iff₀ hm0).mpr hfast
    exact above.trans_le (ordered (Fin.le_last i))
  have witness : BandClearPoint g := by
    apply TailStrip49.bandClearPoint_above51_of_large_slow _ pin ordered fast
    intro f fpin fordered ffast fslow
    by_contra failed
    have positive : 0 < f 4 := by
      have h := fordered (by decide : (0 : Fin 7) ≤ 4)
      linarith
    exact failed (residual f fpin fordered ffast fslow
      (fun cap => lt_of_not_ge fun h => failed
        (TailStrip49.bandClearPoint_of_twoFast fpin fordered cap h))
      (fun cap => lt_of_not_ge fun h => failed
        (TailStrip49.bandClearPoint_of_threeFast fpin fordered cap positive h))
      (fun cap => lt_of_not_ge fun h => failed
        (TailStrip49.bandClearPoint_of_twoFast_cap47 fpin fordered cap h))
      (fun h => TailStrip49.large_prefix_of_failure fpin fordered h failed)
      (fun h => ⟨FiniteRelations.four_slow_above47_of_failure fpin fordered h failed,
        FiniteRelations.large_prefix_of_failure_above2048 fpin fordered h failed⟩)
      (fun h => lt_of_not_ge fun cap => failed
        (FiniteRelations.bandClearPoint_of_fifth_cap108 fpin fordered cap h)) trivial)
  obtain ⟨s, hL, hU, hW, clear⟩ := witness
  exact cascadeLandsBelow17_of_clearPoint hv hm s hL hU hW (clear_of_image himage clear)

#print axioms filterAssembly_of_tail_residual

/-- On the normalized tail, the checked dispatcher either clears, enters one
of its finite kernel families, or bounds the fifth reading in absolute and relative terms. -/
theorem tail_clear_or_nearKernel_or_capped :
    ∃ (B K L : ℝ) (N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧ 0 < K ∧ 0 ≤ L ∧ 0 ≤ E₅ ∧ 0 ≤ E₆ ∧
      ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g →
        BandClearPoint g ∨
        FiniteRelations.NearKernelType N₅ E₅ (fun i : Fin 5 => g i.succ.succ) ∨
        FiniteRelations.NearKernelType N₆ E₆ (fun i : Fin 6 => g i.succ) ∨ (g 4 ≤ B ∧ g 4 ≤ K*g 3 ∧ g 3 ≤ L*g 2) := by
  obtain ⟨B, K, L, N₅, N₆, E₅, E₆, hB, hK, hL, hE₅, hE₆, dispatch⟩ :=
    FiniteRelations.normalized_dispatch_with_relative_gap
  refine ⟨B, K, L, N₅, N₆, E₅, E₆, hB, hK, hL, hE₅, hE₆, fun g pin ordered => ?_⟩
  let v : Fin 3 → ℝ := fun i => g i.succ.succ.succ.succ
  have hv : Monotone v := by
    intro i j hij
    exact ordered ((Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr
      (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij)))) :
      i.succ.succ.succ.succ ≤ j.succ.succ.succ.succ)
  have hcv (i : Fin 3) : g 3 ≤ v i := by
    fin_cases i <;> exact ordered (by decide)
  rcases dispatch (g 1) (g 2) (g 3) v
      (pin ▸ ordered (by decide : (0 : Fin 7) ≤ 1))
      (ordered (by decide)) (ordered (by decide)) hcv hv with
      ⟨t, ⟨hw, h₀, h₁, h₂⟩, h₃, hf⟩ | line | plane | cap
  · left
    refine ⟨8*t, ?_, ?_, ?_, fun i => ?_⟩
    · rcases hw with h | h <;> linarith [h.1]
    · rcases hw with h | h <;> linarith [h.2]
    · rcases hw with h | h
      · exact Or.inl (by linarith [h.2])
      · exact Or.inr (by linarith [h.1])
    rw [show 8*t/8 = t by ring]
    fin_cases i
    · simpa [pin] using h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact hf 0
    · exact hf 1
    · exact hf 2
  · right
    left
    have eq : (fun i : Fin 5 => g i.succ.succ) = Fin.cons (g 2) (Fin.cons (g 3) v) := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ line
  · right
    right
    left
    have eq : (fun i : Fin 6 => g i.succ) = Fin.cons (g 1) (Fin.cons (g 2) (Fin.cons (g 3) v)) := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ plane
  · exact Or.inr (Or.inr (Or.inr cap))

#print axioms tail_clear_or_nearKernel_or_capped

/-- Three explicit residual obligations suffice for the full assembly, with
both near-kernel branches restricted to the surviving tail domain. -/
theorem tail_obligations_suffice :
    ∃ (B K L : ℝ) (N₅ N₆ : ℕ) (E₅ E₆ : ℝ), 1 ≤ B ∧ 0 < K ∧ 0 ≤ L ∧ 0 ≤ E₅ ∧ 0 ≤ E₆ ∧
      (TailResidual (fun g =>
          FiniteRelations.NearKernelType N₅ E₅ (fun i : Fin 5 => g i.succ.succ)) →
        TailResidual (fun g =>
          FiniteRelations.NearKernelType N₆ E₆ (fun i : Fin 6 => g i.succ)) →
        TailResidual (fun g => g 4 ≤ B ∧ g 4 ≤ K*g 3 ∧ g 3 ≤ L*g 2) → LonelyRunnerEight) := by
  obtain ⟨B, K, L, N₅, N₆, E₅, E₆, hB, hK, hL, hE₅, hE₆, dispatch⟩ := tail_clear_or_nearKernel_or_capped
  refine ⟨B, K, L, N₅, N₆, E₅, E₆, hB, hK, hL, hE₅, hE₆, fun line plane capped => ?_⟩
  apply filterAssembly_of_tail_residual
  intro g pin ordered fast slow pair triple wide above128 above2048 above12320 _
  rcases dispatch g pin ordered with clear | hl | hp | hc
  · exact clear
  · exact line g pin ordered fast slow pair triple wide above128 above2048 above12320 hl
  · exact plane g pin ordered fast slow pair triple wide above128 above2048 above12320 hp
  · exact capped g pin ordered fast slow pair triple wide above128 above2048 above12320 hc

#print axioms tail_obligations_suffice

/-- The capped obligation splits into strict prefix coverage at the
dispatcher's own fifth-reading cap and coverage of a bounded residual. -/
theorem capped_tail_of_strict_prefix {B : ℝ} {region : (Fin 7 → ℝ) → Prop}
    (hPrefix : FiniteRelations.StrictFifthCappedPrefix B) :
    ∃ C : ℝ, TailResidual (fun g => region g ∧ g 4 ≤ B ∧ g 6 ≤ C) →
      TailResidual (fun g => region g ∧ g 4 ≤ B) := by
  obtain ⟨C, clear⟩ := (FiniteRelations.strictFifthCappedPrefix_iff_tail_cutoff B).mp hPrefix
  refine ⟨C, fun bounded g pin ordered fast slow pair triple wide at128 at2048 at12320 h => ?_⟩
  by_cases hC : C < g 6
  · exact clear g pin ordered h.2 hC
  · exact bounded g pin ordered fast slow pair triple wide at128 at2048 at12320
      ⟨h.1, h.2, le_of_not_gt hC⟩

#print axioms capped_tail_of_strict_prefix

end Fresh.ChainBoxReplay

namespace Fresh.FiniteRelations

open Set

/-- The compactness append theorem supplies the append hypothesis of the
structural dispatcher for both block sizes. -/
theorem complete_tail_dispatch_of_prefix
    {line : (Fin 5 → ℝ) → Prop} {six : (Fin 6 → ℝ) → Prop}
    {B : ℝ} (hB : 1 ≤ B) (dispatch : TailDispatch line six B 0)
    (prefixClear : ∀ B : ℝ, 1 ≤ B → StrictSixPrefix B) :
    ∃ B' : ℝ, B ≤ B' ∧ TailDispatch line six B' 2 := by
  apply complete_tail_dispatch hB dispatch prefixClear
  intro n hn C clear
  obtain ⟨D, _, hD⟩ := fast_append_of_open_window (k := 5) (n := n)
    (hn.trans (by decide : 2 ≤ 3)) C _ (isOpen_Ioo.union isOpen_Ioo) clear
  exact ⟨D, hD⟩

#print axioms complete_tail_dispatch_of_prefix

end Fresh.FiniteRelations
