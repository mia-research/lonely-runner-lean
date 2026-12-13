import LonelyRunner.LRC.Spec.ArrangementGridN
import LonelyRunner.LRC.Spec.Target

/-!
# Bridges from the endpoint equivalence (E1079)

`existenceAtN_iff_lr` (`ArrangementGridN` §10) makes the reading-set form `ExistenceAtN n` and the
conjecture `LonelyRunnerAtN n` equivalent for `n ≥ 2`.  Every target form in `DoorsN` that was
proved equivalent to (or a consequence of) `ExistenceAtN n` is therefore equivalent to (or a
consequence of) the conjecture.  At order eight the reading-set target `ExistenceAt8` and the
arrangement target `LonelyRunnerAt8` of `Target.lean` are equivalent; before this the two were
only known to be linked through `EightResidual` (`OrderEightCasesN`).

Also: the one-mover special case of `GridDisplacement` (`ArrangementGridN` §4) from
`grid_addon_lon`.  Nothing here proves an owed statement; these are conversions.
-/

namespace LRC.SpecN.EquivalenceBridges

open LRC.SpecN LRC.SpecN.ArrangementGrid

variable {n : ℕ}

theorem cascade_iff_lr (hn : 2 ≤ n) : ExistenceAtN_cascade n ↔ LonelyRunnerAtN n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact target_forms_agree.symm.trans (existenceAtN_iff_lr hn)

theorem flank_iff_lr (hn : 2 ≤ n) : ExistenceAtN_flank n ↔ LonelyRunnerAtN n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact target_flank_iff.symm.trans (existenceAtN_iff_lr hn)

theorem capped_iff_lr (hn : 2 ≤ n) : CascadeCapped n ↔ LonelyRunnerAtN n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact ⟨fun h => (existenceAtN_iff_lr hn).mp (existence_of_capped h),
    fun h => capped_of_existence ((existenceAtN_iff_lr hn).mpr h)⟩

theorem FAM_iff_lr (hn : 2 ≤ n) : FiniteActiveMembership n ↔ LonelyRunnerAtN n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact FAM_iff_existence.trans (existenceAtN_iff_lr hn)

theorem congruence_of_lr (hn : 2 ≤ n) (h : LonelyRunnerAtN n) : ExistenceAtN_congruence n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact congruence_of_existence ((existenceAtN_iff_lr hn).mpr h)

/-- Order eight: the reading-set target of `Target.lean` is `ExistenceAtN 8`. -/
theorem existenceAt8_iff : LRC.Spec.ExistenceAt8 ↔ ExistenceAtN 8 := Iff.rfl

/-- Order eight: the arrangement target of `Target.lean` is `LonelyRunnerAtN 8`. -/
theorem lonelyRunnerAt8_iff : LRC.Spec.LonelyRunnerAt8 ↔ LonelyRunnerAtN 8 := by
  unfold LRC.Spec.LonelyRunnerAt8 LonelyRunnerAtN
  norm_num

/-- **Order eight: the two targets are equivalent.** -/
theorem existenceAt8_iff_lonelyRunnerAt8 : LRC.Spec.ExistenceAt8 ↔ LRC.Spec.LonelyRunnerAt8 :=
  existenceAt8_iff.trans ((existenceAtN_iff_lr (by norm_num)).trans lonelyRunnerAt8_iff.symm)

/-- **One mover off a grid** (the one-mover case of `GridDisplacement`).  On the grid `h·a`
(`h > 0`), runner `j` moved by `η` and every other runner on its grid point; no runner other
than `j` in the subject's slot mod `n`.  If `η/h` is not an integer, the subject `k ≠ j` is
lonely within `max 1 ⌈2/(n ρ)⌉` grid laps, `ρ = circDist (η/h)`. -/
theorem one_mover_lon (hn : 4 ≤ n) {h : ℝ} (hh : 0 < h) (a : Fin n → ℤ) {j k : Fin n}
    (hjk : j ≠ k) (η : ℝ) (hocc : ∀ i, i ≠ k → i ≠ j → ¬ (n : ℤ) ∣ a i - a k)
    (hρ : 0 < circDist (η / h)) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * circDist (η / h))⌉₊ ∧
      Lon n (fun i => h * a i + if i = j then η else 0) k ((n * m + 1) / (n * h)) := by
  have hρ' : circDist (((a j - a k : ℤ) : ℝ) + η / h) = circDist (η / h) := by
    rw [add_comm, circDist_add_int_ag]
  have key := grid_addon_lon hn 0 hh.ne' a hjk (fun i => h * a i + if i = j then η else 0)
    (fun i hij => by simp [hij]) hocc (r := ((a j - a k : ℤ) : ℝ) + η / h)
    (by simp only [if_neg (Ne.symm hjk)]; push_cast; field_simp; ring) (by rwa [hρ'])
  rwa [hρ'] at key

end LRC.SpecN.EquivalenceBridges
