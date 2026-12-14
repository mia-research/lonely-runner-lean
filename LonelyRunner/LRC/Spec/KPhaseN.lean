import LonelyRunner.LRC.Spec.GridBoxN
import LonelyRunner.LRC.Cascade.Together

/-!
# Two extra phases: the k-phase lemma's statement, its 2-SAT steps, and the near-pair bridge (E1100)

A near-pair member of the order-eight four-coordinate box has four core readings `k + c`, its partner, and two
extra readings `y₁, y₂` with independent phases.  `KPhase k₀ w c y₁ y₂`: whatever the extra phases, some
`τ ∈ [0, 2]` clears the four core readings from phase `w` and both extra readings.

Candidates are `τ = (n − w)/kc` (anchor reading `kc = K + c` at band position `n`).  `Blk` says an extra reading
blocks a candidate.  `not_both`: two candidates whose phase difference `(y/kc)(n_b − n_a)` stays in
`[m + 1/4, m + 3/4]` are not both blocked (triangle inequality, `Together.circDist_sub_le`).  The generated
leaves chain these facts as a 2-SAT refutation.

`near_pair4`: with `0 < γ ≤ 1/4`, `|c| ≤ γ` and `KPhase` on the gate-reachable phases
`w ≤ 1/8 + |c|` or `w ≥ 7/8 − |c|`, the member is clear at one time on its four core readings, its partner and
both extra readings.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.unusedVariables false

namespace LRC.SpecN.GridBox

/-- Four core readings `k + c`, `k = k₀, …, k₀ + 3`, from phase `w`, clear at `τ ∈ [0, 2]`. -/
def CoreGood (k₀ : ℕ) (w c τ : ℝ) : Prop :=
  0 ≤ τ ∧ τ ≤ 2 ∧ ∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + 3 → (8 : ℝ)⁻¹ ≤ circDist (w + ((k : ℝ) + c) * τ)

/-- **The k-phase statement** (two extra readings). -/
def KPhase (k₀ : ℕ) (w c y₁ y₂ : ℝ) : Prop :=
  ∀ wy₁ wy₂ : ℝ, ∃ τ : ℝ, CoreGood k₀ w c τ ∧ (8 : ℝ)⁻¹ ≤ circDist (wy₁ + y₁ * τ) ∧
    (8 : ℝ)⁻¹ ≤ circDist (wy₂ + y₂ * τ)

/-- The extra reading `y` with phase `wy` blocks the candidate `τ = (n − w)/kc`. -/
def Blk (wy y w kc n : ℝ) : Prop := circDist (wy + y * ((n - w) / kc)) < (8 : ℝ)⁻¹

theorem kphase_witness {k₀ : ℕ} {w c y₁ y₂ kc n wy₁ wy₂ : ℝ} (hg : CoreGood k₀ w c ((n - w) / kc))
    (h1 : ¬ Blk wy₁ y₁ w kc n) (h2 : ¬ Blk wy₂ y₂ w kc n) :
    ∃ τ : ℝ, CoreGood k₀ w c τ ∧ (8 : ℝ)⁻¹ ≤ circDist (wy₁ + y₁ * τ) ∧
      (8 : ℝ)⁻¹ ≤ circDist (wy₂ + y₂ * τ) :=
  ⟨_, hg, not_lt.1 h1, not_lt.1 h2⟩

/-- **Two separated candidates are not both blocked.** -/
theorem not_both {wy y w kc na nb z0 z1 : ℝ} (m : ℤ) (hkc : 0 < kc) (hz0 : z0 ≤ y / kc) (hz1 : y / kc ≤ z1)
    (hD : 0 < nb - na) (h1 : (m : ℝ) + 1 / 4 ≤ z0 * (nb - na)) (h2 : z1 * (nb - na) ≤ (m : ℝ) + 3 / 4) :
    ¬ (Blk wy y w kc na ∧ Blk wy y w kc nb) := by
  rintro ⟨ha, hb⟩
  unfold Blk at ha hb
  have e : (wy + y * ((nb - w) / kc)) - (wy + y * ((na - w) / kc)) = (y / kc) * (nb - na) := by
    field_simp; ring
  have hs : (4 : ℝ)⁻¹ ≤ circDist ((y / kc) * (nb - na)) := by
    have a1 := mul_le_mul_of_nonneg_right hz0 hD.le
    have a2 := mul_le_mul_of_nonneg_right hz1 hD.le
    exact clear_between (by norm_num) m (by norm_num; linarith) (by norm_num; linarith)
  have t := Together.circDist_sub_le (wy + y * ((nb - w) / kc)) (wy + y * ((na - w) / kc))
  rw [e] at t
  norm_num at hs ha hb
  linarith

/-- **Near-pair bridge, two extra readings** (order eight). -/
theorem near_pair4 {γ c y₁ y₂ : ℝ} (k₀ : ℕ) (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hcγ : |c| ≤ γ)
    (hkp : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → (w ≤ 1 / 8 + |c| ∨ 7 / 8 - |c| ≤ w) → KPhase k₀ w c y₁ y₂) :
    ∃ t : ℝ, 0 < t ∧ (8 : ℝ)⁻¹ ≤ circDist (γ * t) ∧
      (∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + 3 → (8 : ℝ)⁻¹ ≤ circDist (((k : ℝ) + c) * t)) ∧
      (8 : ℝ)⁻¹ ≤ circDist (y₁ * t) ∧ (8 : ℝ)⁻¹ ≤ circDist (y₂ * t) := by
  set m : ℤ := ⌈1 / (8 * γ)⌉ with hm
  have hm1 : 1 / (8 * γ) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < 1 / (8 * γ) + 1 := Int.ceil_lt_add_one _
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
  -- the gate: |c m| ≤ 1/8 + |c|
  have e8 : γ * (1 / (8 * γ)) = (8 : ℝ)⁻¹ := by field_simp
  have hcm : |c * m| ≤ 1 / 8 + |c| := by
    rw [abs_mul, abs_of_pos hm0]
    have h1 : |c| * m ≤ |c| * (1 / (8 * γ) + 1) := mul_le_mul_of_nonneg_left hm2.le (abs_nonneg c)
    have h2 : |c| * (1 / (8 * γ)) ≤ γ * (1 / (8 * γ)) := mul_le_mul_of_nonneg_right hcγ (by positivity)
    linarith
  have hgate : Int.fract (c * m) ≤ 1 / 8 + |c| ∨ 7 / 8 - |c| ≤ Int.fract (c * m) := by
    have hc4 : |c| ≤ 1 / 4 := hcγ.trans hγ4
    rcases le_or_gt 0 (c * m) with h | h
    · left
      rw [Int.fract_eq_self.2 ⟨h, by have := (abs_le.1 hcm).2; linarith⟩]
      exact (le_abs_self _).trans hcm
    · right
      have hfl : ⌊c * m⌋ = -1 := by
        rw [Int.floor_eq_iff]; constructor
        · have := (abs_le.1 hcm).1; push_cast; linarith
        · push_cast; linarith
      rw [Int.fract, hfl]; push_cast
      have := (abs_le.1 hcm).1; linarith
  obtain ⟨τ, ⟨hτ0, hτ2, hk⟩, hy₁, hy₂⟩ := hkp (Int.fract (c * m)) (Int.fract_nonneg _)
    (Int.fract_lt_one _).le hgate (Int.fract (y₁ * m)) (Int.fract (y₂ * m))
  have hcf : c * m = ⌊c * m⌋ + Int.fract (c * m) := (Int.floor_add_fract _).symm
  have hyf₁ : y₁ * m = ⌊y₁ * m⌋ + Int.fract (y₁ * m) := (Int.floor_add_fract _).symm
  have hyf₂ : y₂ * m = ⌊y₂ * m⌋ + Int.fract (y₂ * m) := (Int.floor_add_fract _).symm
  refine ⟨m + τ, by linarith, ?_, ?_, ?_, ?_⟩
  · have hγm : (8 : ℝ)⁻¹ ≤ γ * m := by nlinarith
    have hγm2 : γ * m ≤ (8 : ℝ)⁻¹ + γ := by nlinarith
    have hγτ : γ * τ ≤ 2 * γ := by nlinarith
    exact clear_between (by norm_num) 0 (by push_cast; nlinarith [mul_nonneg hγ.le hτ0])
      (by push_cast; nlinarith)
  · intro k hk1 hk2
    have e : ((k : ℝ) + c) * (m + τ) =
        (((k : ℤ) * m + ⌊c * m⌋ : ℤ) : ℝ) + (Int.fract (c * m) + ((k : ℝ) + c) * τ) := by
      push_cast; linear_combination hcf
    rw [e, cd_int_add]
    exact hk k hk1 hk2
  · have e : y₁ * (m + τ) = ((⌊y₁ * m⌋ : ℤ) : ℝ) + (Int.fract (y₁ * m) + y₁ * τ) := by
      linear_combination hyf₁
    rw [e, cd_int_add]; exact hy₁
  · have e : y₂ * (m + τ) = ((⌊y₂ * m⌋ : ℤ) : ℝ) + (Int.fract (y₂ * m) + y₂ * τ) := by
      linear_combination hyf₂
    rw [e, cd_int_add]; exact hy₂

end LRC.SpecN.GridBox
