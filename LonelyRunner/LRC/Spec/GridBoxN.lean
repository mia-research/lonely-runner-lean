import LonelyRunner.LRC.Spec.DoorsN

/-!
# The two-coordinate GRID box (E1094, E1095)

Box `V = (1, …, n−2, n−1+δ, n+ε)`, `0 ≤ δ, ε ≤ 1`, `γ = 1 + ε − δ > 0`.

* `per_lap`: readings `w + (k + c) τ`, `k ∈ [2, N−1]` real, are all in one clear band `[j + 1/N, j + 1 − 1/N]`
  at some `τ` with `τ (2 + c) ≤ 2/N`, whenever `(N − 2) c ≥ −2`.  This is the per-lap lemma: at an integer
  time the outsider's core readings share the phase `w`.
* `wedge`: an outsider whose core readings are `k + c` (`k = 2, …, N−1`) and whose pair reading is `γ` is
  lonely when the pair window `[1/(Nγ), (N−1)/(Nγ)]` is at least `1 + 2/(N(2 + c))` long.
* `lonely_of_abs`: the bridge to `LonelyForSubject` through `|v i − v k|`.
* `clear_ratio`: one affine certificate step.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.GridBox

open LRC.SpecN

theorem clear_between {N x : ℝ} (hN : 2 ≤ N) (j : ℤ) (h1 : (j : ℝ) + N⁻¹ ≤ x) (h2 : x ≤ j + 1 - N⁻¹) :
    N⁻¹ ≤ circDist x := by
  have hfr : Int.fract x = x - j := by
    rw [Int.fract_eq_iff]
    have : (0 : ℝ) < N⁻¹ := by positivity
    exact ⟨by linarith, by linarith, ⟨j, by ring⟩⟩
  unfold circDist; rw [hfr]
  exact le_min (by linarith) (by linarith)

/-- **Per-lap lemma.** -/
theorem per_lap {N c w : ℝ} (hN : 5 ≤ N) (hc : -2 ≤ (N - 2) * c) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ∃ τ : ℝ, ∃ j : ℤ, 0 ≤ τ ∧ τ * (2 + c) ≤ 2 / N ∧
      ∀ k : ℝ, 2 ≤ k → k ≤ N - 1 → (j : ℝ) + N⁻¹ ≤ w + (k + c) * τ ∧ w + (k + c) * τ ≤ j + 1 - N⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hc2 : 0 < 2 + c := by
    by_contra h; push_neg at h; nlinarith
  have hinv : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
  have hi0 : 0 < N⁻¹ := by positivity
  have hi5 : N⁻¹ ≤ 1 / 5 := by rw [inv_le_comm₀ hN0 (by norm_num)]; linarith
  -- the shared estimate: for 0 ≤ u ≤ 2/N, (N − 3) u ≤ (1 − 2/N)(2 + c)
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * N⁻¹ → (N - 3) * u ≤ (1 - 2 * N⁻¹) * (2 + c) := by
    intro u hu0 hu1
    have e1 : (N - 3) * u ≤ (N - 3) * (2 * N⁻¹) := mul_le_mul_of_nonneg_left hu1 (by linarith)
    have e2 : (1 - 2 * N⁻¹) * (2 + c) * N = (N - 2) * (2 + c) := by
      have : (1 - 2 * N⁻¹) * N = N - 2 := by rw [sub_mul, mul_assoc, hinv]; ring
      calc (1 - 2 * N⁻¹) * (2 + c) * N = ((1 - 2 * N⁻¹) * N) * (2 + c) := by ring
        _ = _ := by rw [this]
    have e3 : (N - 3) * (2 * N⁻¹) * N = 2 * N - 6 := by
      calc (N - 3) * (2 * N⁻¹) * N = 2 * (N - 3) * (N⁻¹ * N) := by ring
        _ = _ := by rw [hinv]; ring
    have : (N - 3) * (2 * N⁻¹) * N ≤ (1 - 2 * N⁻¹) * (2 + c) * N := by rw [e2, e3]; nlinarith
    have := le_of_mul_le_mul_right this hN0
    linarith
  -- one band reached from below: τ (2 + c) = u, the k = 2 reading sits at j + 1/N
  have band : ∀ (j : ℤ) (u : ℝ), 0 ≤ u → u ≤ 2 * N⁻¹ → w + u = j + N⁻¹ →
      ∀ k : ℝ, 2 ≤ k → k ≤ N - 1 →
        (j : ℝ) + N⁻¹ ≤ w + (k + c) * (u / (2 + c)) ∧ w + (k + c) * (u / (2 + c)) ≤ j + 1 - N⁻¹ := by
    intro j u hu0 hu1 hwu k hk2 hkN
    set τ := u / (2 + c) with hτdef
    have hτ : τ * (2 + c) = u := by rw [hτdef]; field_simp
    have hτ0 : 0 ≤ τ := div_nonneg hu0 hc2.le
    have lo : (2 + c) * τ ≤ (k + c) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0
    have hi : (k + c) * τ ≤ (N - 1 + c) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0
    have kk := key u hu0 hu1
    have : (N - 3) * τ ≤ 1 - 2 * N⁻¹ := by
      have h' : (N - 3) * τ * (2 + c) ≤ (1 - 2 * N⁻¹) * (2 + c) := by
        calc (N - 3) * τ * (2 + c) = (N - 3) * (τ * (2 + c)) := by ring
          _ = (N - 3) * u := by rw [hτ]
          _ ≤ _ := kk
      exact le_of_mul_le_mul_right h' hc2
    constructor <;> nlinarith
  by_cases h1 : w < N⁻¹
  · refine ⟨(N⁻¹ - w) / (2 + c), 0, div_nonneg (by linarith) hc2.le, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc2.ne']; rw [div_eq_mul_inv]; linarith
    · exact band 0 (N⁻¹ - w) (by linarith) (by linarith) (by push_cast; ring)
  by_cases h2 : w ≤ 1 - N⁻¹
  · push_neg at h1
    refine ⟨0, 0, le_rfl, by rw [zero_mul]; positivity, fun k _ _ => ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · push_neg at h1 h2
    refine ⟨(1 + N⁻¹ - w) / (2 + c), 1, div_nonneg (by linarith) hc2.le, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc2.ne']; rw [div_eq_mul_inv]; linarith
    · exact band 1 (1 + N⁻¹ - w) (by linarith) (by linarith) (by push_cast; ring)

/-- **The corner wedge.** -/
theorem wedge {N γ c : ℝ} (hN : 5 ≤ N) (hc : -2 ≤ (N - 2) * c) (hγ : 0 < γ)
    (hwin : γ * (1 + 2 / N / (2 + c)) ≤ 1 - 2 / N) :
    ∃ t : ℝ, 0 < t ∧ N⁻¹ ≤ circDist (γ * t) ∧
      ∀ k : ℝ, 2 ≤ k → k ≤ N - 1 → (∃ z : ℤ, (z : ℝ) = k) → N⁻¹ ≤ circDist ((k + c) * t) := by
  have hN0 : 0 < N := by linarith
  have hc2 : 0 < 2 + c := by
    by_contra h; push_neg at h; nlinarith
  set m : ℤ := ⌈1 / (N * γ)⌉ with hm
  have hm1 : 1 / (N * γ) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < 1 / (N * γ) + 1 := Int.ceil_lt_add_one _
  have hNγ : 0 < N * γ := mul_pos hN0 hγ
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
  set w := Int.fract (c * m) with hw
  obtain ⟨τ, j, hτ0, hτ, hband⟩ := per_lap hN hc (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hwf : c * m = ⌊c * m⌋ + w := (Int.floor_add_fract _).symm
  refine ⟨m + τ, by linarith, ?_, ?_⟩
  · -- the pair reading
    have hγm : N⁻¹ ≤ γ * m := by
      have : γ * (1 / (N * γ)) = N⁻¹ := by field_simp
      nlinarith
    have hγm2 : γ * m ≤ N⁻¹ + γ := by
      have : γ * (1 / (N * γ)) = N⁻¹ := by field_simp
      nlinarith
    have hτle : τ ≤ 2 / N / (2 + c) := by rw [le_div_iff₀ hc2]; exact hτ
    have hγτ : γ * τ ≤ γ * (2 / N / (2 + c)) := mul_le_mul_of_nonneg_left hτle hγ.le
    have h2N : 2 / N = 2 * N⁻¹ := by ring
    refine clear_between (by linarith) 0 (by push_cast; nlinarith [mul_nonneg hγ.le hτ0]) ?_
    push_cast; nlinarith
  · intro k hk2 hkN ⟨z, hz⟩
    obtain ⟨b1, b2⟩ := hband k hk2 hkN
    have e : (k + c) * (m + τ) = ((z * m + ⌊c * m⌋ + j : ℤ) : ℝ) + (w + (k + c) * τ - j) := by
      push_cast; rw [hz]; linear_combination (m : ℝ) * 0 + hwf
    rw [e]
    refine clear_between (by linarith) (z * m + ⌊c * m⌋ + j) ?_ ?_ <;> push_cast <;> linarith

/-- **Bridge** to `LonelyForSubject` through the readings `|v i − v k|`. -/
theorem lonely_of_abs {n : ℕ} [Fact (2 ≤ n)] (v : Fin n → ℝ) (k : Fin n) (t : ℝ) (ht : 0 < t)
    (h : ∀ i, i ≠ k → (n : ℝ)⁻¹ ≤ circDist (|v i - v k| * t)) : LonelyForSubject v k := by
  refine ⟨t, ht, fun i hi => ?_⟩
  rw [sep_eq]
  rcases le_total 0 (v i - v k) with hp | hp
  · have := h i hi; rwa [abs_of_nonneg hp] at this
  · have := h i hi
    rw [abs_of_nonpos hp, neg_mul, Flanks.circDist_neg] at this; exact this

/-- **One certificate step.**  If `(m + 1/N) rᵢ ≤ q |x| ≤ (m + 1 − 1/N) rᵢ` then `|x|` is clear at
`t = q / rᵢ`. -/
theorem clear_ratio {N : ℝ} (hN : 2 ≤ N) (x ri q : ℝ) (m : ℤ) (hri : 0 < ri)
    (h1 : (m + N⁻¹) * ri ≤ q * |x|) (h2 : q * |x| ≤ (m + 1 - N⁻¹) * ri) :
    N⁻¹ ≤ circDist (|x| * (q / ri)) := by
  have e : |x| * (q / ri) = q * |x| / ri := by ring
  rw [e]
  refine clear_between hN m ?_ ?_
  · rw [le_div_iff₀ hri]; linarith
  · rw [div_le_iff₀ hri]; linarith

/-- A certificate step in the shape the generated proofs meet: the reading `X` equals the affine `r`. -/
theorem clear_at {N : ℝ} (hN : 2 ≤ N) {X r ri q t : ℝ} (m : ℤ) (ht : t = q / ri) (hri : 0 < ri)
    (hX : X = r) (h1 : (m + N⁻¹) * ri ≤ q * r) (h2 : q * r ≤ (m + 1 - N⁻¹) * ri) :
    N⁻¹ ≤ circDist (X * t) := by
  rw [ht, hX, show r * (q / ri) = q * r / ri by ring]
  refine clear_between hN m ?_ ?_
  · rw [le_div_iff₀ hri]; linarith
  · rw [div_le_iff₀ hri]; linarith

theorem clear_eq {N X r t : ℝ} (hX : X = r) (h : N⁻¹ ≤ circDist (r * t)) : N⁻¹ ≤ circDist (X * t) := by
  rw [hX]; exact h

/-- **The corner wedge at order eight**, in the form the box uses: drift `c ≥ −1/3`, gap `0 < γ ≤ 1/3`. -/
theorem wedge8 {γ c : ℝ} (hc : -1 / 3 ≤ c) (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) :
    ∃ t : ℝ, 0 < t ∧ (8 : ℝ)⁻¹ ≤ circDist (γ * t) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ 7 → (8 : ℝ)⁻¹ ≤ circDist (((k : ℝ) + c) * t) := by
  have hc2 : 0 < 2 + c := by linarith
  have hX : 2 / 8 / (2 + c) ≤ 3 / 20 := by rw [div_le_iff₀ hc2]; linarith
  obtain ⟨t, ht, hp, hk⟩ := wedge (N := 8) (c := c) (by norm_num) (by linarith) hγ (by nlinarith)
  exact ⟨t, ht, hp, fun k h2 h7 => hk k (by exact_mod_cast h2) (by norm_num; exact_mod_cast h7) ⟨k, by simp⟩⟩

/-- A phase step for the two-phase certificate: reading `wo + ro τ` with `τ = num / ri`. -/
theorem clear_phase {wo ro ri num τ : ℝ} (m : ℤ) (hri : 0 < ri) (ht : τ = num / ri)
    (h1 : (m + (8 : ℝ)⁻¹) * ri ≤ wo * ri + ro * num) (h2 : wo * ri + ro * num ≤ (m + 1 - (8 : ℝ)⁻¹) * ri) :
    (8 : ℝ)⁻¹ ≤ circDist (wo + ro * τ) := by
  have e : wo + ro * τ = (wo * ri + ro * num) / ri := by rw [ht]; field_simp
  rw [e]
  refine clear_between (by norm_num) m ?_ ?_
  · rw [le_div_iff₀ hri]; linarith
  · rw [div_le_iff₀ hri]; linarith

/-- **The two-phase statement** (order eight): from core phase `w` (five consecutive readings `k + c`,
`k = k₀, …, k₀ + 4`) and third phase `wy` (reading `y`), some `τ ∈ [0, 2]` clears all six. -/
def TwoPhase (k₀ : ℕ) (w wy c y : ℝ) : Prop :=
  ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 2 ∧ (∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + 4 → (8 : ℝ)⁻¹ ≤ circDist (w + ((k : ℝ) + c) * τ)) ∧
    (8 : ℝ)⁻¹ ≤ circDist (wy + y * τ)

theorem cd_int_add (z : ℤ) (x : ℝ) : circDist ((z : ℝ) + x) = circDist x := by
  unfold circDist; rw [Int.fract_intCast_add]

/-- **Near-collision bridge** (order eight).  A pair member with pair gap `0 < γ ≤ 1/4`, five core readings
`k + c` (`k = k₀, …, k₀ + 4`) and third reading `y` is lonely, given the two-phase lemma for its `(c, y)`:
start at `m = ⌈1/(8γ)⌉`; `[m, m + 2]` lies in the pair window `[1/(8γ), 7/(8γ)]`. -/
theorem near_pair {γ c y : ℝ} (k₀ : ℕ) (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (htp : ∀ w wy : ℝ, 0 ≤ w → w ≤ 1 → 0 ≤ wy → wy ≤ 1 → TwoPhase k₀ w wy c y) :
    ∃ t : ℝ, 0 < t ∧ (8 : ℝ)⁻¹ ≤ circDist (γ * t) ∧
      (∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + 4 → (8 : ℝ)⁻¹ ≤ circDist (((k : ℝ) + c) * t)) ∧
      (8 : ℝ)⁻¹ ≤ circDist (y * t) := by
  set m : ℤ := ⌈1 / (8 * γ)⌉ with hm
  have hm1 : 1 / (8 * γ) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < 1 / (8 * γ) + 1 := Int.ceil_lt_add_one _
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
  obtain ⟨τ, hτ0, hτ2, hk, hy⟩ := htp (Int.fract (c * m)) (Int.fract (y * m)) (Int.fract_nonneg _)
    (Int.fract_lt_one _).le (Int.fract_nonneg _) (Int.fract_lt_one _).le
  have hcf : c * m = ⌊c * m⌋ + Int.fract (c * m) := (Int.floor_add_fract _).symm
  have hyf : y * m = ⌊y * m⌋ + Int.fract (y * m) := (Int.floor_add_fract _).symm
  refine ⟨m + τ, by linarith, ?_, ?_, ?_⟩
  · have e : γ * (1 / (8 * γ)) = (8 : ℝ)⁻¹ := by field_simp
    have hγm : (8 : ℝ)⁻¹ ≤ γ * m := by nlinarith
    have hγm2 : γ * m ≤ (8 : ℝ)⁻¹ + γ := by nlinarith
    have hγτ : γ * τ ≤ 2 * γ := by nlinarith
    exact clear_between (by norm_num) 0 (by push_cast; nlinarith [mul_nonneg hγ.le hτ0]) (by push_cast; nlinarith)
  · intro k hk1 hk2
    have e : ((k : ℝ) + c) * (m + τ) =
        (((k : ℤ) * m + ⌊c * m⌋ : ℤ) : ℝ) + (Int.fract (c * m) + ((k : ℝ) + c) * τ) := by
      push_cast; linear_combination hcf
    rw [e, cd_int_add]
    exact hk k hk1 hk2
  · have e : y * (m + τ) = ((⌊y * m⌋ : ℤ) : ℝ) + (Int.fract (y * m) + y * τ) := by
      linear_combination hyf
    rw [e, cd_int_add]
    exact hy

end LRC.SpecN.GridBox
