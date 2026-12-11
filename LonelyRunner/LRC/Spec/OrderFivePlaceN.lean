import LonelyRunner.LRC.Spec.OrderFourRegionsN

/-!
# Order five: the AP's global instants, and the slow reading's window

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v1.md`.

* `ap_global_five` — at the AP `s, s+1, …, s+4`, every runner is lonely at `u/5` for every
  `u ∈ {1, 2, 3, 4}` (the `φ(5)` law).
* `one_clear_five` — the slowest reading `1` is clear while `R = 5t ∈ [1, 4]`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFivePlace

open ConstructionN MomentIterationN LRC.SpecN.OrderFourWords

theorem clear_of_int_not_dvd5 (z : ℤ) (h : z % 5 ≠ 0) :
    ((5 : ℕ) : ℝ)⁻¹ ≤ circDist ((z : ℝ) / 5) := by
  have hz : z = 5 * (z / 5) + z % 5 := (Int.mul_ediv_add_emod z 5).symm
  have hr0 : 0 ≤ z % 5 := Int.emod_nonneg z (by norm_num)
  have hr5 : z % 5 < 5 := Int.emod_lt_of_pos z (by norm_num)
  have hr : z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  have hzr : (z : ℝ) = 5 * ((z / 5 : ℤ) : ℝ) + ((z % 5 : ℤ) : ℝ) := by exact_mod_cast hz
  have h5 : ((5 : ℕ) : ℝ)⁻¹ = 1 / 5 := by norm_num
  apply clear_of_between_n (by norm_num) (z / 5)
  · rw [h5]; rcases hr with h1 | h1 | h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith
  · rw [h5]; rcases hr with h1 | h1 | h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith

/-- **The AP's global isolation at order five (`φ(5)` law).** -/
theorem ap_global_five (s : ℝ) (u : ℤ) (hu : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) (i j : Fin 5)
    (hij : i ≠ j) :
    ((5 : ℕ) : ℝ)⁻¹ ≤
      circDist ((s + (i : ℕ)) * ((u : ℝ) / 5) - (s + (j : ℕ)) * ((u : ℝ) / 5)) := by
  have e : (s + (i : ℕ)) * ((u : ℝ) / 5) - (s + (j : ℕ)) * ((u : ℝ) / 5)
      = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * u : ℤ) / 5 := by push_cast; ring
  rw [e]
  apply clear_of_int_not_dvd5
  fin_cases i <;> fin_cases j <;> simp at hij <;> rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The slowest reading is clear while `R = 5t ∈ [1, 4]`. -/
theorem one_clear_five {t : ℝ} (h1 : 1 ≤ 5 * t) (h4 : 5 * t ≤ 4) :
    ((5 : ℕ) : ℝ)⁻¹ ≤ circDist (1 * t) := by
  rw [one_mul]
  apply clear_of_between_n (by norm_num) 0
  · push_cast; linarith
  · push_cast; linarith

end LRC.SpecN.OrderFivePlace
