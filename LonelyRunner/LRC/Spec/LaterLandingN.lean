import LonelyRunner.LRC.Spec.SlotExitN

/-!
# The off runner's later landing: the next fold of the core (E1093)

Order six, arrangement `1, 2, 3, 4, 5, 5 + δ`, subject `5 + δ`: readings `δ` and `k + δ`, `k = 1, …, 4`.
`T* = 1/(6δ)`, `F = ⌊T*⌋`, `τ = fract T*`.  At `t = T* + D` the reading `k + δ` reads
`(k τ + (k + δ) D) + 1/6` modulo an integer (`phase`), so it is clear iff
`fract (k τ + (k + δ) D) ≤ 2/3` (`SlotExit.shift_clear_iff`).

`later_landing`: for `0 < δ < 1/2` and `τ ∉ A = [0, 1/6] ∪ {1/3} ∪ [1/2, 5/9] ∪ {2/3}`, with `c = 1/2` when
`τ < 1/2` and `c = 1` otherwise, the first lonely instant is `T = T* + 4 (c − τ)/(4 + δ)`: every reading is
clear at `T`, and at every `s ∈ (0, T)` some reading is blocked.  Below `T*` the reading `δ` blocks; on
`[T*, T)` a chain of the readings `k + δ`, each blocked while `k τ + (k + δ) D` lies within `1/3` below an
integer, covers the interval (`cover_A` … `cover_D2`, one per range of `τ`).

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.LaterLanding

open LRC.SpecN.ArrangementGrid LRC.SpecN.SlotExit

/-- The phase of reading `k + δ` at `T* + D`. -/
theorem phase {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (D : ℝ) :
    ((k : ℝ) + δ) * (1 / (((6 : ℕ) : ℝ) * δ) + D) =
      ((k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D) + ((6 : ℕ) : ℝ)⁻¹ +
        (((k : ℤ) * ⌊1 / (((6 : ℕ) : ℝ) * δ)⌋ : ℤ) : ℝ) := by
  have hdT : δ * (1 / (((6 : ℕ) : ℝ) * δ)) = ((6 : ℕ) : ℝ)⁻¹ := by field_simp
  have hF := Int.floor_add_fract (1 / (((6 : ℕ) : ℝ) * δ))
  set Ts := 1 / (((6 : ℕ) : ℝ) * δ)
  have : ((k : ℝ) + δ) * (Ts + D) = (k : ℝ) * Ts + δ * Ts + ((k : ℝ) + δ) * D := by ring
  rw [this, hdT]
  conv_lhs => rw [← hF]
  push_cast; ring

theorem blocked_of {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (D : ℝ) (j : ℤ)
    (h1 : (j : ℝ) + 2 / 3 < (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D)
    (h2 : (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D < j + 1) :
    circDist (((k : ℝ) + δ) * (1 / (((6 : ℕ) : ℝ) * δ) + D)) < ((6 : ℕ) : ℝ)⁻¹ := by
  rw [phase hδ, circDist_add_int_ag]
  by_contra hc
  push_neg at hc
  have := (shift_clear_iff (n := 6) (by norm_num) _).mp hc
  set x := (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D
  have hfr : Int.fract x = x - j := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨j, by ring⟩⟩
  rw [hfr] at this
  norm_num at this
  linarith

theorem clear_of {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (D : ℝ) (j : ℤ)
    (h1 : (j : ℝ) ≤ (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D)
    (h2 : (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D ≤ j + 2 / 3) :
    ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * (1 / (((6 : ℕ) : ℝ) * δ) + D)) := by
  rw [phase hδ, circDist_add_int_ag, shift_clear_iff (n := 6) (by norm_num)]
  set x := (k : ℝ) * Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) + ((k : ℝ) + δ) * D
  have hfr : Int.fract x = x - j := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨j, by ring⟩⟩
  rw [hfr]; norm_num; linarith

/-- The covering conclusion: some reading `k + δ`, `k ∈ {1, 2, 3, 4}`, has its phase within `1/3`
below an integer. -/
def Covered (τ δ D : ℝ) : Prop :=
  ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∃ j : ℤ,
    (j : ℝ) + 2 / 3 < (k : ℝ) * τ + ((k : ℝ) + δ) * D ∧ (k : ℝ) * τ + ((k : ℝ) + δ) * D < j + 1

theorem cover_A {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ0 : 2 / 3 < τ) (hτ1 : τ < 1)
    (hD : 0 ≤ D) (hDT : (4 + δ) * D < 4 * (1 - τ)) : Covered τ δ D := by
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hD
  by_cases h1 : (1 + δ) * D < 1 - τ
  · exact ⟨1, by simp, 0, by push_cast; nlinarith, by push_cast; nlinarith⟩
  by_cases h2 : (2 + δ) * D < 2 - 2 * τ
  · refine ⟨2, by simp, 1, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]
  by_cases h3 : (3 + δ) * D < 3 - 3 * τ
  · refine ⟨3, by simp, 2, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 3 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]
  · refine ⟨4, by simp, 3, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 4 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]

theorem cover_B {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ0 : 5 / 9 < τ) (hτ1 : τ < 2 / 3)
    (hD : 0 ≤ D) (hDT : (4 + δ) * D < 4 * (1 - τ)) : Covered τ δ D := by
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hD
  by_cases h0 : (3 + δ) * D < 2 - 3 * τ
  · exact ⟨3, by simp, 1, by push_cast; nlinarith, by push_cast; nlinarith⟩
  by_cases h1 : (1 + δ) * D < 1 - τ
  · refine ⟨1, by simp, 0, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h0
    nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ 1 + δ), mul_pos hδ (by linarith : (0 : ℝ) < 2 / 3 - τ)]
  by_cases h2 : (2 + δ) * D < 2 - 2 * τ
  · refine ⟨2, by simp, 1, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]
  by_cases h3 : (3 + δ) * D < 3 - 3 * τ
  · refine ⟨3, by simp, 2, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 3 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]
  · refine ⟨4, by simp, 3, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 4 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]

theorem cover_C {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ0 : 1 / 3 < τ) (hτ1 : τ < 1 / 2)
    (hD : 0 ≤ D) (hDT : (4 + δ) * D < 4 * (1 / 2 - τ)) : Covered τ δ D := by
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hD
  by_cases h2 : (2 + δ) * D < 1 - 2 * τ
  · exact ⟨2, by simp, 0, by push_cast; nlinarith, by push_cast; nlinarith⟩
  · refine ⟨4, by simp, 1, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 4 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]

theorem cover_D1 {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 3)
    (hD : 0 ≤ D) (hDT : (4 + δ) * D < 4 * (1 / 2 - τ)) : Covered τ δ D := by
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hD
  by_cases h3 : (3 + δ) * D < 1 - 3 * τ
  · exact ⟨3, by simp, 0, by push_cast; nlinarith, by push_cast; nlinarith⟩
  by_cases h2 : (2 + δ) * D < 1 - 2 * τ
  · refine ⟨2, by simp, 0, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 + δ), mul_pos hδ (by linarith : (0 : ℝ) < 1 / 3 - τ)]
  · refine ⟨4, by simp, 1, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 4 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]

theorem cover_D2 {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ0 : 1 / 6 < τ) (hτ1 : τ ≤ 2 / 9)
    (hD : 0 ≤ D) (hDT : (4 + δ) * D < 4 * (1 / 2 - τ)) : Covered τ δ D := by
  have hδD : 0 ≤ δ * D := mul_nonneg hδ.le hD
  by_cases h4 : (4 + δ) * D < 1 - 4 * τ
  · exact ⟨4, by simp, 0, by push_cast; nlinarith, by push_cast; nlinarith⟩
  by_cases h3 : (3 + δ) * D < 1 - 3 * τ
  · refine ⟨3, by simp, 0, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h4
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 3 + δ), mul_pos hδ (by linarith : (0 : ℝ) < 1 / 3 - τ)]
  by_cases h2 : (2 + δ) * D < 1 - 2 * τ
  · refine ⟨2, by simp, 0, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 + δ), mul_pos hδ (by linarith : (0 : ℝ) < 1 / 3 - τ)]
  · refine ⟨4, by simp, 1, ?_, by push_cast; nlinarith⟩
    push_cast; push_neg at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 4 + δ), mul_pos hδ (by linarith : (0 : ℝ) < τ)]

/-- At the landing with `c = 1`: reading `k + δ` reads in `[k, k + 2/3]`. -/
theorem land_one {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ : 5 / 9 < τ)
    (hDT : (4 + δ) * D = 4 * (1 - τ)) (hD0 : 0 ≤ D) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ((k : ℤ) : ℝ) ≤ (k : ℝ) * τ + ((k : ℝ) + δ) * D ∧
      (k : ℝ) * τ + ((k : ℝ) + δ) * D ≤ ((k : ℤ) : ℝ) + 2 / 3 := by
  have hk4R : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hδD := mul_nonneg hδ.le hD0
  have hb : δ * D ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hδ2.le hD0
  have hD1 : D ≤ 1 - τ := by nlinarith
  have key : 4 * ((k : ℝ) * τ + ((k : ℝ) + δ) * D) = 4 * k + (4 - k) * (δ * D) := by
    have : 4 * D = 4 - 4 * τ - δ * D := by linarith
    linear_combination (k : ℝ) * this
  have h43 : (4 - (k : ℝ)) * (δ * D) ≤ 3 * (δ * D) := by
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  push_cast
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - k) hδD]
  · nlinarith

/-- At the landing with `c = 1/2`: reading `k + δ` reads in `[j, j + 2/3]` when `4j ≤ 2k ≤ 4j + 2`. -/
theorem land_half {τ δ D : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ : 1 / 6 < τ)
    (hDT : (4 + δ) * D = 4 * (1 / 2 - τ)) (hD0 : 0 ≤ D) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (j : ℤ)
    (hj1 : 4 * (j : ℝ) ≤ 2 * k) (hj2 : 2 * (k : ℝ) ≤ 4 * j + 2) :
    (j : ℝ) ≤ (k : ℝ) * τ + ((k : ℝ) + δ) * D ∧ (k : ℝ) * τ + ((k : ℝ) + δ) * D ≤ (j : ℝ) + 2 / 3 := by
  have hk4R : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hδD := mul_nonneg hδ.le hD0
  have hb : δ * D ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hδ2.le hD0
  have hD1 : D ≤ 1 / 2 - τ := by nlinarith
  have key : 4 * ((k : ℝ) * τ + ((k : ℝ) + δ) * D) = 2 * k + (4 - k) * (δ * D) := by
    have : 4 * D = 2 - 4 * τ - δ * D := by linarith
    linear_combination (k : ℝ) * this
  have h43 : (4 - (k : ℝ)) * (δ * D) ≤ 3 * (δ * D) := by nlinarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - k) hδD]
  · nlinarith

/-- **The off runner's later landing** (order six, `1, 2, 3, 4, 5, 5 + δ`, subject `5 + δ`).
For `0 < δ < 1/2` and `τ = fract (1/(6δ))` outside the anchor set `A`, with `c = 1/2` for `τ < 1/2` and
`c = 1` otherwise, the instant `T = 1/(6δ) + 4 (c − τ)/(4 + δ)` is lonely for the readings `δ, 1 + δ, …,
4 + δ`, and every earlier positive instant is blocked by one of them. -/
theorem later_landing {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {τ c : ℝ}
    (hτdef : τ = Int.fract (1 / (((6 : ℕ) : ℝ) * δ)))
    (hcase : (1 / 6 < τ ∧ τ < 1 / 3 ∧ c = 1 / 2) ∨ (1 / 3 < τ ∧ τ < 1 / 2 ∧ c = 1 / 2) ∨
      (5 / 9 < τ ∧ τ < 2 / 3 ∧ c = 1) ∨ (2 / 3 < τ ∧ c = 1)) :
    ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (δ * (1 / (((6 : ℕ) : ℝ) * δ) + 4 * (c - τ) / (4 + δ))) ∧
      (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
        ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * (1 / (((6 : ℕ) : ℝ) * δ) + 4 * (c - τ) / (4 + δ)))) ∧
      ∀ s : ℝ, 0 < s → s < 1 / (((6 : ℕ) : ℝ) * δ) + 4 * (c - τ) / (4 + δ) →
        circDist (δ * s) < ((6 : ℕ) : ℝ)⁻¹ ∨
          ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), circDist (((k : ℝ) + δ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
  have hτ1 : τ < 1 := by rw [hτdef]; exact Int.fract_lt_one _
  have h4 : (0 : ℝ) < 4 + δ := by linarith
  set Ts := 1 / (((6 : ℕ) : ℝ) * δ) with hTs
  set DT := 4 * (c - τ) / (4 + δ) with hDTdef
  have hDT : (4 + δ) * DT = 4 * (c - τ) := by rw [hDTdef]; field_simp
  have hcτ : 0 < c - τ ∧ c - τ < 1 / 2 := by
    rcases hcase with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ <;> constructor <;> linarith
  have hDT0 : 0 ≤ DT := by rw [hDTdef]; apply div_nonneg <;> linarith
  have hDT1 : DT ≤ c - τ := by nlinarith [mul_nonneg hδ.le hDT0]
  have hdT : δ * Ts = ((6 : ℕ) : ℝ)⁻¹ := by rw [hTs]; field_simp
  refine ⟨?_, ?_, fun s hs hsT => ?_⟩
  · -- reading δ at T
    have e : δ * (Ts + DT) = ((6 : ℕ) : ℝ)⁻¹ + δ * DT := by rw [mul_add, hdT]
    have hb : δ * DT ≤ (1 / 2) * DT := mul_le_mul_of_nonneg_right hδ2.le hDT0
    rw [e, clear_iff, fract_of_mem (by positivity) (by norm_num; nlinarith)]
    constructor
    · linarith [mul_nonneg hδ.le hDT0]
    · norm_num; nlinarith
  · intro k hk
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, (j : ℝ) ≤ (k : ℝ) * τ + ((k : ℝ) + δ) * DT ∧
        (k : ℝ) * τ + ((k : ℝ) + δ) * DT ≤ (j : ℝ) + 2 / 3 := by
      have hk1 : 1 ≤ k := by omega
      have hk4 : k ≤ 4 := by omega
      rcases hcase with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · rcases hk' with rfl | rfl | rfl | rfl
        · exact ⟨0, land_half hδ hδ2 a hDT hDT0 1 le_rfl (by norm_num) 0 (by norm_num) (by norm_num)⟩
        · exact ⟨1, land_half hδ hδ2 a hDT hDT0 2 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)⟩
        · exact ⟨1, land_half hδ hδ2 a hDT hDT0 3 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)⟩
        · exact ⟨2, land_half hδ hδ2 a hDT hDT0 4 (by norm_num) le_rfl 2 (by norm_num) (by norm_num)⟩
      · rcases hk' with rfl | rfl | rfl | rfl
        · exact ⟨0, land_half hδ hδ2 (by linarith) hDT hDT0 1 le_rfl (by norm_num) 0 (by norm_num) (by norm_num)⟩
        · exact ⟨1, land_half hδ hδ2 (by linarith) hDT hDT0 2 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)⟩
        · exact ⟨1, land_half hδ hδ2 (by linarith) hDT hDT0 3 (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)⟩
        · exact ⟨2, land_half hδ hδ2 (by linarith) hDT hDT0 4 (by norm_num) le_rfl 2 (by norm_num) (by norm_num)⟩
      · exact ⟨k, land_one hδ hδ2 a hDT hDT0 k hk1 hk4⟩
      · exact ⟨k, land_one hδ hδ2 (by linarith) hDT hDT0 k hk1 hk4⟩
    rw [hτdef] at hj1 hj2
    exact clear_of hδ k DT j hj1 hj2
  · by_cases hsT' : s < Ts
    · exact Or.inl ((slot_exit (n := 6) (by norm_num) hδ ∅).1 s hs hsT')
    · push_neg at hsT'
      right
      set D := s - Ts with hD
      have hs' : s = Ts + D := by rw [hD]; ring
      have hD0 : 0 ≤ D := by rw [hD]; linarith
      have hDlt : (4 + δ) * D < 4 * (c - τ) := by
        rw [← hDT]; exact mul_lt_mul_of_pos_left (by rw [hD]; linarith) h4
      have hcov : Covered τ δ D := by
        rcases hcase with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
        · by_cases h29 : τ ≤ 2 / 9
          · exact cover_D2 hδ hδ2 a h29 hD0 hDlt
          · exact cover_D1 hδ hδ2 (by push_neg at h29; exact h29) b hD0 hDlt
        · exact cover_C hδ hδ2 a b hD0 hDlt
        · exact cover_B hδ hδ2 a b hD0 hDlt
        · exact cover_A hδ hδ2 a hτ1 hD0 hDlt
      obtain ⟨k, hk, j, h1, h2⟩ := hcov
      rw [hτdef] at h1 h2
      exact ⟨k, hk, by rw [hs']; exact blocked_of hδ k D j h1 h2⟩

/-- **Order six, `δ = 1/m` with `m ≡ 5 (mod 6)`:** the off runner is first lonely at
`m/6 + 2m/(3(4m + 1))`. -/
theorem later_landing_five_mod_six {m : ℕ} (hm : m % 6 = 5) :
    let δ : ℝ := 1 / m
    let T : ℝ := m / 6 + 2 * m / (3 * (4 * m + 1))
    ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (δ * T) ∧
      (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * T)) ∧
      ∀ s : ℝ, 0 < s → s < T →
        circDist (δ * s) < ((6 : ℕ) : ℝ)⁻¹ ∨
          ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), circDist (((k : ℝ) + δ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
  intro δ T
  have hm5 : 5 ≤ m := by omega
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have hδ : 0 < δ := by positivity
  have hδ2 : δ < 1 / 2 := by
    show (1 : ℝ) / m < 1 / 2
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hTs : (1 : ℝ) / (((6 : ℕ) : ℝ) * δ) = ((m / 6 : ℕ) : ℝ) + 5 / 6 := by
    have h := Nat.div_add_mod m 6
    rw [hm] at h
    have hR : (m : ℝ) = 6 * ((m / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast h.symm
    show (1 : ℝ) / (((6 : ℕ) : ℝ) * (1 / m)) = _
    push_cast; rw [hR]; field_simp
  have hτ : (5 / 6 : ℝ) = Int.fract (1 / (((6 : ℕ) : ℝ) * δ)) := by
    rw [hTs]
    have : ((m / 6 : ℕ) : ℝ) + 5 / 6 = 5 / 6 + (((m / 6 : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]; ring
    rw [this, Int.fract_add_intCast, fract_of_mem (by norm_num) (by norm_num)]
  have hT : T = 1 / (((6 : ℕ) : ℝ) * δ) + 4 * (1 - 5 / 6) / (4 + δ) := by
    show (m : ℝ) / 6 + 2 * m / (3 * (4 * m + 1)) = 1 / (((6 : ℕ) : ℝ) * (1 / m)) + 4 * (1 - 5 / 6) / (4 + 1 / m)
    have : (0 : ℝ) < m := by linarith
    push_cast; field_simp; ring
  rw [hT]
  exact later_landing hδ hδ2 hτ (Or.inr (Or.inr (Or.inr ⟨by norm_num, rfl⟩)))

theorem fract_le_of {x : ℝ} (j : ℤ) (h1 : (j : ℝ) ≤ x) (h2 : x ≤ j + 2 / 3) : Int.fract x ≤ 2 / 3 := by
  have : Int.fract x = x - j := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨j, by ring⟩⟩
  rw [this]; linarith

/-- **The anchor set.**  On `A = [0, 1/6] ∪ {1/3} ∪ [1/2, 5/9] ∪ {2/3}` every `fract (k τ)`,
`k = 1, …, 4`, is at most `2/3`. -/
theorem anchor_fract {τ : ℝ}
    (hA : (0 ≤ τ ∧ τ ≤ 1 / 6) ∨ τ = 1 / 3 ∨ (1 / 2 ≤ τ ∧ τ ≤ 5 / 9) ∨ τ = 2 / 3) :
    ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), Int.fract ((k : ℝ) * τ) ≤ 2 / 3 := by
  intro k hk
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
  rcases hA with ⟨a, b⟩ | rfl | ⟨a, b⟩ | rfl <;> rcases hk' with rfl | rfl | rfl | rfl
  all_goals first
    | exact fract_le_of 0 (by push_cast; linarith) (by push_cast; linarith)
    | exact fract_le_of 1 (by push_cast; linarith) (by push_cast; linarith)
    | exact fract_le_of 2 (by push_cast; linarith) (by push_cast; linarith)
    | exact fract_le_of 0 (by norm_num) (by norm_num)
    | exact fract_le_of 1 (by norm_num) (by norm_num)
    | exact fract_le_of 2 (by norm_num) (by norm_num)

/-- **The off runner's first lonely instant, every case** (`0 < δ < 1/2`): there is an instant `T` at
which the readings `δ, 1 + δ, …, 4 + δ` of subject `5 + δ` are all clear, with some reading blocked at
every `s ∈ (0, T)`.  `T = T*` when `fract T* ∈ A` (`slot_exit` with `anchor_fract`); otherwise
`T = T* + 4 (c − fract T*)/(4 + δ)` (`later_landing`). -/
theorem off_runner_landing {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ T : ℝ, ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (δ * T) ∧
      (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * T)) ∧
      ∀ s : ℝ, 0 < s → s < T →
        circDist (δ * s) < ((6 : ℕ) : ℝ)⁻¹ ∨
          ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), circDist (((k : ℝ) + δ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
  set Ts := 1 / (((6 : ℕ) : ℝ) * δ) with hTs
  set τ := Int.fract Ts with hτ
  have h0 : 0 ≤ τ := Int.fract_nonneg _
  have h1 : τ < 1 := Int.fract_lt_one _
  have anchor : ((0 ≤ τ ∧ τ ≤ 1 / 6) ∨ τ = 1 / 3 ∨ (1 / 2 ≤ τ ∧ τ ≤ 5 / 9) ∨ τ = 2 / 3) →
      ∃ T : ℝ, ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (δ * T) ∧
        (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * T)) ∧
        ∀ s : ℝ, 0 < s → s < T →
          circDist (δ * s) < ((6 : ℕ) : ℝ)⁻¹ ∨
            ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), circDist (((k : ℝ) + δ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
    intro hA
    obtain ⟨hb, hc, hiff⟩ := slot_exit (n := 6) (by norm_num) hδ ({1, 2, 3, 4} : Finset ℕ)
    refine ⟨Ts, hc, hiff.mpr fun k hk => ?_, fun s hs hsT => Or.inl (hb s hs hsT)⟩
    have e : (k : ℝ) * Ts = (k : ℝ) * τ + (((k : ℤ) * ⌊Ts⌋ : ℤ) : ℝ) := by
      have := Int.floor_add_fract Ts
      rw [hτ]; push_cast
      conv_lhs => rw [← this]
      ring
    rw [e, Int.fract_add_intCast]
    have := anchor_fract hA k hk
    norm_num; linarith
  by_cases a1 : τ ≤ 1 / 6
  · exact anchor (Or.inl ⟨h0, a1⟩)
  push_neg at a1
  by_cases a2 : τ < 1 / 3
  · exact ⟨_, later_landing hδ hδ2 hτ (Or.inl ⟨a1, a2, rfl⟩)⟩
  push_neg at a2
  by_cases a3 : τ = 1 / 3
  · exact anchor (Or.inr (Or.inl a3))
  have a3' : 1 / 3 < τ := lt_of_le_of_ne a2 (Ne.symm a3)
  by_cases a4 : τ < 1 / 2
  · exact ⟨_, later_landing hδ hδ2 hτ (Or.inr (Or.inl ⟨a3', a4, rfl⟩))⟩
  push_neg at a4
  by_cases a5 : τ ≤ 5 / 9
  · exact anchor (Or.inr (Or.inr (Or.inl ⟨a4, a5⟩)))
  push_neg at a5
  by_cases a6 : τ < 2 / 3
  · exact ⟨_, later_landing hδ hδ2 hτ (Or.inr (Or.inr (Or.inl ⟨a5, a6, rfl⟩)))⟩
  push_neg at a6
  by_cases a7 : τ = 2 / 3
  · exact anchor (Or.inr (Or.inr (Or.inr a7)))
  exact ⟨_, later_landing hδ hδ2 hτ
    (Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne a6 (Ne.symm a7), rfl⟩)))⟩

end LRC.SpecN.LaterLanding
