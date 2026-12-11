import LonelyRunner.LRC.Spec.OrderFourRegionsN
import LonelyRunner.LRC.Spec.RealFiveN

/-!
# Order five: the AP's global instants, and the slow reading's window

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v1.md`.

* `ap_global_five` — at the AP `s, s+1, …, s+4`, every runner is lonely at `u/5` for every
  `u ∈ {1, 2, 3, 4}` (the `φ(5)` law).
* `one_clear_five` — the slowest reading `1` is clear while `R = 5t ∈ [1, 4]`.
* `five_first_isolation` — for at most four positive readings with least `a`, some iterate `T` of
  the cascade from `1/(5a)` is fixed and lonely, and it is the subject's first lonely instant.  The
  existence of the fixed iterate comes from `existenceAtN_five` through `target_forms_agree`; it
  gives no bound on the number of moves and no word.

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

/-- A lonely instant is at or after the bound `1/(n a)` of the least reading `a`. -/
theorem bound_le_of_lonely {n : ℕ} [Fact (2 ≤ n)] {ds : Finset ℝ} {a s : ℝ} (ha : a ∈ ds)
    (ha0 : 0 < a) (hs : 0 < s) (hl : Lonely n ds s) : 1 / ((n : ℝ) * a) ≤ s := by
  have hn0 : (0 : ℝ) < n := by
    have : 2 ≤ n := Fact.out
    exact_mod_cast (by omega : 0 < n)
  have h := hl a ha
  have hc := circDist_le_abs_sub_int (a * s) 0
  rw [Int.cast_zero, sub_zero, abs_of_pos (mul_pos ha0 hs)] at hc
  have h1 : (n : ℝ)⁻¹ ≤ a * s := le_trans h hc
  rw [div_le_iff₀ (mul_pos hn0 ha0)]
  have : 1 ≤ (n : ℝ) * (a * s) := by
    have := mul_le_mul_of_nonneg_left h1 hn0.le
    rwa [mul_inv_cancel₀ hn0.ne'] at this
  nlinarith

/-- **Order five: the cascade lands at the first lonely instant.** -/
theorem five_first_isolation {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d) (hcard : ds.card ≤ 4)
    {a : ℝ} (ha : a ∈ ds) (hmin : ∀ d ∈ ds, a ≤ d) :
    ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / ((5 : ℕ) * a))) = (move 5 ds)^[N] (1 / ((5 : ℕ) * a)) ∧
      Lonely 5 ds ((move 5 ds)^[N] (1 / ((5 : ℕ) * a))) ∧
      ∀ s, 0 < s → Lonely 5 ds s → (move 5 ds)^[N] (1 / ((5 : ℕ) * a)) ≤ s := by
  haveI : Fact (2 ≤ 5) := ⟨by norm_num⟩
  obtain ⟨N, hN⟩ := (LRC.SpecN.target_forms_agree (n := 5)).mp LRC.OrderFiveN.existenceAtN_five
    ds hpos (by simpa using hcard) ⟨a, ha⟩ a ha hmin
  refine ⟨N, hN, lonely_of_fixed hpos hN, fun s hs hl => ?_⟩
  exact iterate_le_of_lonely hpos hl (bound_le_of_lonely ha (hpos a ha) hs hl) N

end LRC.SpecN.OrderFivePlace
