import LonelyRunner.LRC.Spec.OrderSixMiddleN

/-!
# Order six, high speed: the lap-escape lemma and the two gap boxes

Order-six model (RULES v6 rule 3: a lower-order study case, not an order-eight step).
Readings `1 ≤ b ≤ c ≤ d ≤ e`, offsets `c - b ∈ [p₀, p₁]`, `d - b ∈ [D₀, D₁]`.

* `zone_or_clear`: a closed piece of `e` either holds a clear instant or lies in one open zone.
* `escape`: pieces `[x₀ + tΔ, x₀ + tΔ + ℓ]`, `t = 0, …, T`; if `s = eΔ - 6k` has `|s| < 4` and
  `T|s| ≥ 2 - eℓ`, some piece holds a clear instant of `e`.
* `gap_far_box`: `b, c, d` clear on a piece of length `λ/d` in every lap of `b` across a window of
  length `W`; then the tuple is lonely or `|e - k b| < Em`, `k = round (e / b)`, `(W - 6/B) Em ≥ 2 - λ`.
* `gap_near_box`: `e = k b + E'` with `E'` in a box; a point condition on four phases.
-/

namespace LRC.SpecN.OrderSixGap

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual
  OrderSixLift OrderSixChain

/-- A closed piece `[a, a + ℓ]` of `e`: a clear instant, or inside one open zone. -/
theorem zone_or_clear {e a ℓ : ℝ} (he : 0 < e) (hℓ : 0 ≤ ℓ) :
    (∃ R, a ≤ R ∧ R ≤ a + ℓ ∧ ∃ j : ℤ, 6 * (j : ℝ) + 1 ≤ e * R ∧ e * R ≤ 6 * j + 5) ∨
    ∃ l : ℤ, 6 * (l : ℝ) - 1 < e * a ∧ e * (a + ℓ) < 6 * l + 1 := by
  set l : ℤ := ⌊(e * a + 1) / 6⌋ with hl
  have hl1 : (l : ℝ) ≤ (e * a + 1) / 6 := Int.floor_le _
  have hl2 : (e * a + 1) / 6 < (l : ℝ) + 1 := Int.lt_floor_add_one _
  have hea : e * a ≤ e * (a + ℓ) := by nlinarith
  by_cases h1 : 6 * (l : ℝ) + 1 ≤ e * a
  · exact Or.inl ⟨a, le_rfl, by linarith, l, h1, by linarith⟩
  by_cases h0 : e * a ≤ 6 * (l : ℝ) - 1
  · exact Or.inl ⟨a, le_rfl, by linarith, l - 1, by push_cast; linarith, by push_cast; linarith⟩
  by_cases h2 : 6 * (l : ℝ) + 1 ≤ e * (a + ℓ)
  · refine Or.inl ⟨(6 * l + 1) / e, ?_, ?_, l, ?_, ?_⟩
    · rw [le_div_iff₀ he]; linarith
    · rw [div_le_iff₀ he]; linarith
    · rw [mul_div_cancel₀ _ he.ne']
    · rw [mul_div_cancel₀ _ he.ne']; linarith
  · exact Or.inr ⟨l, by linarith, by linarith⟩

/-- **Lap escape.** -/
theorem escape {e x₀ Δ ℓ : ℝ} {k : ℤ} (T : ℕ) (he : 0 < e) (hℓ : 0 ≤ ℓ)
    (hs : |e * Δ - 6 * k| < 4) (hT : 2 - e * ℓ ≤ (T : ℝ) * |e * Δ - 6 * k|) :
    ∃ t : ℕ, t ≤ T ∧ ∃ R, x₀ + t * Δ ≤ R ∧ R ≤ x₀ + t * Δ + ℓ ∧
      ∃ j : ℤ, 6 * (j : ℝ) + 1 ≤ e * R ∧ e * R ≤ 6 * j + 5 := by
  by_contra hne
  push_neg at hne
  -- every piece lies in one zone
  have hz : ∀ t : ℕ, t ≤ T → ∃ l : ℤ, 6 * (l : ℝ) - 1 < e * (x₀ + t * Δ) ∧
      e * (x₀ + t * Δ + ℓ) < 6 * l + 1 := by
    intro t ht
    rcases zone_or_clear (a := x₀ + t * Δ) he hℓ with ⟨R, h1, h2, j, hj1, hj2⟩ | h
    · exact absurd hj2 (not_le.mpr (hne t ht R h1 h2 j hj1))
    · exact h
  obtain ⟨l₀, h0a, h0b⟩ := hz 0 (Nat.zero_le _)
  set s := e * Δ - 6 * k with hsdef
  have hsa := abs_lt.mp hs
  have heℓ0 : 0 ≤ e * ℓ := mul_nonneg he.le hℓ
  -- the zone index moves by exactly `k` per lap
  have key : ∀ t : ℕ, t ≤ T → 6 * ((l₀ + t * k : ℤ) : ℝ) - 1 < e * (x₀ + t * Δ) ∧
      e * (x₀ + t * Δ + ℓ) < 6 * ((l₀ + t * k : ℤ) : ℝ) + 1 := by
    intro t
    induction t with
    | zero => intro _; simpa using And.intro h0a h0b
    | succ t ih =>
      intro ht
      obtain ⟨ia, ib⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨l', la, lb⟩ := hz (t + 1) ht
      have hstep : e * (x₀ + ((t + 1 : ℕ) : ℝ) * Δ) = e * (x₀ + t * Δ) + 6 * k + s := by
        push_cast; rw [hsdef]; ring
      have hstep' : e * (x₀ + ((t + 1 : ℕ) : ℝ) * Δ + ℓ) = e * (x₀ + t * Δ + ℓ) + 6 * k + s := by
        push_cast; rw [hsdef]; ring
      have hexp : e * (x₀ + t * Δ + ℓ) = e * (x₀ + t * Δ) + e * ℓ := by ring
      push_cast at ia ib
      set L : ℝ := (l₀ : ℝ) + t * k
      have u1 : 6 * ((l' : ℝ) - L - k) < 6 := by
        rw [hstep'] at lb; rw [hstep] at la; linarith
      have u2 : -6 < 6 * ((l' : ℝ) - L - k) := by
        rw [hstep'] at lb; rw [hstep] at la; linarith
      have hn : l' - (l₀ + t * k) - k = 0 := by
        have a1 : ((l' - (l₀ + t * k) - k : ℤ) : ℝ) < 1 := by push_cast; linarith
        have a2 : (-1 : ℝ) < ((l' - (l₀ + t * k) - k : ℤ) : ℝ) := by push_cast; linarith
        have b1 : l' - (l₀ + t * k) - k < 1 := by exact_mod_cast a1
        have b2 : -1 < l' - (l₀ + t * k) - k := by exact_mod_cast a2
        omega
      have hl' : l' = l₀ + ((t + 1 : ℕ) : ℤ) * k := by push_cast; linarith
      rw [← hl']; exact ⟨la, lb⟩
  obtain ⟨ta, tb⟩ := key T le_rfl
  push_cast at ta tb
  have hTx : e * (x₀ + T * Δ) = e * x₀ + T * (6 * k) + T * s := by rw [hsdef]; ring
  have hTx' : e * (x₀ + T * Δ + ℓ) = e * x₀ + e * ℓ + T * (6 * k) + T * s := by rw [hsdef]; ring
  have h0b' : e * x₀ + e * ℓ < 6 * l₀ + 1 := by simpa [mul_add] using h0b
  have h0a' : 6 * (l₀ : ℝ) - 1 < e * x₀ := by simpa using h0a
  rw [hTx] at ta; rw [hTx'] at tb
  have c1 : (T : ℝ) * s < 2 - e * ℓ := by nlinarith
  have c2 : -(2 - e * ℓ) < (T : ℝ) * s := by nlinarith
  have hTs : (T : ℝ) * |s| < 2 - e * ℓ := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T), ← abs_mul]
    exact abs_lt.mpr ⟨c2, c1⟩
  linarith

/-- An affine lower bound on `[S, U]` from its two ends. -/
theorem affine_lo {α S U R lo : ℝ} (hSR : S ≤ R) (hRU : R ≤ U) (h1 : lo ≤ α * S) (h2 : lo ≤ α * U) :
    lo ≤ α * R := by
  rcases le_total 0 α with h | h
  · exact h1.trans (mul_le_mul_of_nonneg_left hSR h)
  · exact h2.trans (mul_le_mul_of_nonpos_left hRU h)

/-- An affine upper bound on `[S, U]` from its two ends. -/
theorem affine_hi {α S U R hi : ℝ} (hSR : S ≤ R) (hRU : R ≤ U) (h1 : α * S ≤ hi) (h2 : α * U ≤ hi) :
    α * R ≤ hi := by
  rcases le_total 0 α with h | h
  · exact (mul_le_mul_of_nonneg_left hRU h).trans h2
  · exact (mul_le_mul_of_nonpos_left hSR h).trans h1

/-- The instant `R₀ = (6j + φ)/b`, `j = ⌈(bS - φ)/6⌉`, in `[S, S + 6/B)`. -/
theorem start_point {b B S φ : ℝ} (hB : 0 < B) (hbB : B ≤ b) :
    ∃ j : ℤ, S ≤ (6 * j + φ) / b ∧ (6 * j + φ) / b < S + 6 / B ∧
      b * ((6 * j + φ) / b) = 6 * j + φ := by
  have hb0 : 0 < b := by linarith
  refine ⟨⌈(b * S - φ) / 6⌉, ?_, ?_, by field_simp⟩
  · have := Int.le_ceil ((b * S - φ) / 6)
    rw [le_div_iff₀ hb0]; linarith
  · have := Int.ceil_lt_add_one ((b * S - φ) / 6)
    have h6 : 6 / b ≤ 6 / B := div_le_div_of_nonneg_left (by norm_num) hB hbB
    have : (6 * (⌈(b * S - φ) / 6⌉ : ℝ) + φ) / b < S + 6 / b := by
      rw [div_lt_iff₀ hb0, add_mul, div_mul_cancel₀ _ hb0.ne']; linarith
    linarith

/-- **Near box.** `e = k b + E'`, `E' ∈ [E₀, E₁]`: all five readings clear at `R₀`. -/
theorem gap_near_box {b c d e B S φ p₀ p₁ D₀ D₁ E₀ E₁ : ℝ} {k m m' m'' : ℤ}
    (hB : 0 < B) (hbB : B ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hp₀ : 0 ≤ p₀) (hpl : p₀ ≤ c - b) (hpu : c - b ≤ p₁)
    (hD₀ : 0 ≤ D₀) (hDl : D₀ ≤ d - b) (hDu : d - b ≤ D₁)
    (hEl : E₀ ≤ e - k * b) (hEu : e - k * b ≤ E₁)
    (hS1 : 1 ≤ S) (hS5 : S + 6 / B ≤ 5) (hφ1 : 1 ≤ φ) (hφ5 : φ ≤ 5)
    (hm1 : 6 * (m : ℝ) + 1 - φ ≤ p₀ * S) (hm2 : p₁ * (S + 6 / B) ≤ 6 * (m : ℝ) + 5 - φ)
    (hn1 : 6 * (m' : ℝ) + 1 - φ ≤ D₀ * S) (hn2 : D₁ * (S + 6 / B) ≤ 6 * (m' : ℝ) + 5 - φ)
    (he1 : 6 * (m'' : ℝ) + 1 - k * φ ≤ E₀ * S) (he2 : 6 * (m'' : ℝ) + 1 - k * φ ≤ E₀ * (S + 6 / B))
    (he3 : E₁ * S ≤ 6 * (m'' : ℝ) + 5 - k * φ) (he4 : E₁ * (S + 6 / B) ≤ 6 * (m'' : ℝ) + 5 - k * φ) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  obtain ⟨j, hSR, hRS, hbR⟩ := start_point (S := S) (φ := φ) hB hbB
  set R₀ := (6 * (j : ℝ) + φ) / b with hR₀
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hp₁ : 0 ≤ p₁ := by linarith
  have hD₁ : 0 ≤ D₁ := by linarith
  have hp1 : p₀ * S ≤ (c - b) * R₀ :=
    (mul_le_mul_of_nonneg_left hSR hp₀).trans (mul_le_mul_of_nonneg_right hpl hR₀0)
  have hp2 : (c - b) * R₀ ≤ p₁ * (S + 6 / B) :=
    (mul_le_mul_of_nonneg_right hpu hR₀0).trans (mul_le_mul_of_nonneg_left hRS.le hp₁)
  have hq1 : D₀ * S ≤ (d - b) * R₀ :=
    (mul_le_mul_of_nonneg_left hSR hD₀).trans (mul_le_mul_of_nonneg_right hDl hR₀0)
  have hq2 : (d - b) * R₀ ≤ D₁ * (S + 6 / B) :=
    (mul_le_mul_of_nonneg_right hDu hR₀0).trans (mul_le_mul_of_nonneg_left hRS.le hD₁)
  have hE1 : E₀ * R₀ ≤ (e - k * b) * R₀ := mul_le_mul_of_nonneg_right hEl hR₀0
  have hE2 : (e - k * b) * R₀ ≤ E₁ * R₀ := mul_le_mul_of_nonneg_right hEu hR₀0
  have hE3 : 6 * (m'' : ℝ) + 1 - k * φ ≤ E₀ * R₀ := affine_lo hSR hRS.le he1 he2
  have hE4 : E₁ * R₀ ≤ 6 * (m'' : ℝ) + 5 - k * φ := affine_hi hSR hRS.le he3 he4
  have hcR : c * R₀ = b * R₀ + (c - b) * R₀ := by ring
  have hdR : d * R₀ = b * R₀ + (d - b) * R₀ := by ring
  have heR : e * R₀ = k * (b * R₀) + (e - k * b) * R₀ := by ring
  refine ⟨R₀, by linarith, by linarith, ?_⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h | h | h
  · rw [h]; exact clear_six 0 (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six j (by linarith) (by linarith)
  · rw [h]; exact clear_six (j + m) (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six (j + m') (by push_cast; linarith) (by push_cast; linarith)
  · have heR' : e * R₀ = 6 * ((k : ℝ) * j) + k * φ + (e - k * b) * R₀ := by rw [heR, hbR]; ring
    rw [h]; exact clear_six (k * j + m'') (by push_cast; linarith) (by push_cast; linarith)

/-- **Far box.** `b, c, d` are clear on `[x_t, x_t + λ/d]` for every lap `t ≤ ⌊Wb/6⌋` of a window; by
`escape`, `e` is clear in one of them unless `e` is within `Em` of the multiple `round (e/b) · b`. -/
theorem gap_far_box {b c d e B S φ p₀ p₁ D₀ D₁ lam W Em : ℝ} {m m' : ℤ}
    (hB : 0 < B) (hbB : B ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hp₀ : 0 ≤ p₀) (hpl : p₀ ≤ c - b) (hpu : c - b ≤ p₁)
    (hD₀ : 0 ≤ D₀) (hDl : D₀ ≤ d - b) (hDu : d - b ≤ D₁)
    (hlam : 0 ≤ lam) (hlam2 : lam ≤ 2) (hW : 6 / B < W) (hEm : 2 - lam ≤ (W - 6 / B) * Em)
    (hS1 : 1 ≤ S) (hS5 : S + 6 / B + W + lam / B ≤ 5) (hφ1 : 1 ≤ φ) (hφ5 : φ + lam ≤ 5)
    (hm1 : 6 * (m : ℝ) + 1 - φ ≤ p₀ * S) (hm2 : p₁ * (S + W + 6 / B) ≤ 6 * (m : ℝ) + 5 - lam - φ)
    (hn1 : 6 * (m' : ℝ) + 1 - φ ≤ D₀ * S) (hn2 : D₁ * (S + W + 6 / B) ≤ 6 * (m' : ℝ) + 5 - lam - φ) :
    (∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6)) ∨
      |e - (round (e / b) : ℝ) * b| < Em := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  set k : ℤ := round (e / b) with hk
  by_cases hfar : Em ≤ |e - (k : ℝ) * b|
  swap
  · exact Or.inr (not_le.mp hfar)
  left
  obtain ⟨j, hSR, hRS, hbR⟩ := start_point (S := S) (φ := φ) hB hbB
  set R₀ := (6 * (j : ℝ) + φ) / b with hR₀
  set ℓ := lam / d with hℓdef
  set Δ := 6 / b with hΔ
  set T : ℕ := ⌊W * b / 6⌋₊ with hTdef
  have hℓ0 : 0 ≤ ℓ := div_nonneg hlam hd0.le
  have hΔ0 : 0 < Δ := by positivity
  have hW0 : 0 < W := lt_of_le_of_lt (by positivity) hW
  -- the number of laps
  have hT1 : (T : ℝ) ≤ W * b / 6 := Nat.floor_le (by positivity)
  have hT2 : W * b / 6 < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTΔ : (T : ℝ) * Δ ≤ W := by
    rw [hΔ, mul_div_assoc', div_le_iff₀ hb0]; linarith
  have h6B : 6 / b ≤ 6 / B := div_le_div_of_nonneg_left (by norm_num) hB hbB
  have hTΔ' : W - 6 / B ≤ (T : ℝ) * Δ := by
    have : W - 6 / b ≤ (T : ℝ) * Δ := by
      rw [hΔ, mul_div_assoc', le_div_iff₀ hb0, sub_mul, div_mul_cancel₀ _ hb0.ne']; linarith
    linarith
  -- the step of `e` per lap
  have hround : |e / b - k| ≤ 1 / 2 := abs_sub_round _
  have hsform : e * Δ - 6 * k = 6 / b * (e - k * b) := by rw [hΔ]; field_simp
  have habs : |e * Δ - 6 * k| = 6 / b * |e - k * b| := by
    rw [hsform, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / b)]
  have hEk : |e - k * b| ≤ b / 2 := by
    have : e - k * b = b * (e / b - k) := by field_simp
    rw [this, abs_mul, abs_of_pos hb0]
    have := mul_le_mul_of_nonneg_left hround hb0.le; linarith
  have hs : |e * Δ - 6 * k| < 4 := by
    rw [habs]
    have : 6 / b * |e - k * b| ≤ 6 / b * (b / 2) := mul_le_mul_of_nonneg_left hEk (by positivity)
    have h3 : 6 / b * (b / 2) = 3 := by field_simp; ring
    linarith
  have heℓ : lam ≤ e * ℓ := by
    rw [hℓdef, mul_div_assoc', le_div_iff₀ hd0]
    have := mul_le_mul_of_nonneg_left hde hlam; linarith [mul_comm e lam, mul_comm d lam]
  have hEm0 : 0 ≤ Em := by
    by_contra hneg; push_neg at hneg
    have : (W - 6 / B) * Em < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  have hT : 2 - e * ℓ ≤ (T : ℝ) * |e * Δ - 6 * k| := by
    have e1 : (T : ℝ) * |e * Δ - 6 * k| = ((T : ℝ) * Δ) * |e - k * b| := by rw [habs, hΔ]; ring
    rw [e1]
    have e2 : (W - 6 / B) * Em ≤ (W - 6 / B) * |e - k * b| :=
      mul_le_mul_of_nonneg_left hfar (by linarith)
    have e3 : (W - 6 / B) * |e - k * b| ≤ ((T : ℝ) * Δ) * |e - k * b| :=
      mul_le_mul_of_nonneg_right hTΔ' (abs_nonneg _)
    linarith
  obtain ⟨t, ht, R, hR1, hR2, je, hje1, hje2⟩ := escape (x₀ := R₀) T he0 hℓ0 hs hT
  -- the other readings on piece `t`
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  have htΔ : (t : ℝ) * Δ ≤ W := (mul_le_mul_of_nonneg_right htT hΔ0.le).trans hTΔ
  have htΔ0 : 0 ≤ (t : ℝ) * Δ := by positivity
  set x := R₀ + t * Δ with hx
  have hbx : b * x = 6 * ((j : ℝ) + t) + φ := by
    rw [hx, mul_add, hbR, hΔ]; field_simp; ring
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hSx : S ≤ x := by linarith
  have hxU : x ≤ S + W + 6 / B := by linarith
  have hp₁ : 0 ≤ p₁ := by linarith
  have hD₁ : 0 ≤ D₁ := by linarith
  have hp1 : p₀ * S ≤ (c - b) * x :=
    (mul_le_mul_of_nonneg_left hSx hp₀).trans (mul_le_mul_of_nonneg_right hpl hx0)
  have hp2 : (c - b) * x ≤ p₁ * (S + W + 6 / B) :=
    (mul_le_mul_of_nonneg_right hpu hx0).trans (mul_le_mul_of_nonneg_left hxU hp₁)
  have hq1 : D₀ * S ≤ (d - b) * x :=
    (mul_le_mul_of_nonneg_left hSx hD₀).trans (mul_le_mul_of_nonneg_right hDl hx0)
  have hq2 : (d - b) * x ≤ D₁ * (S + W + 6 / B) :=
    (mul_le_mul_of_nonneg_right hDu hx0).trans (mul_le_mul_of_nonneg_left hxU hD₁)
  have hRx : R - x ≤ ℓ := by linarith
  have hRx0 : 0 ≤ R - x := by linarith
  have mv : ∀ q, 0 < q → q ≤ d → q * x ≤ q * R ∧ q * R ≤ q * x + lam := by
    intro q hq hqd
    have a1 := mul_le_mul_of_nonneg_left hRx hq.le
    have a2 : q * ℓ ≤ lam := by
      rw [hℓdef, mul_div_assoc', div_le_iff₀ hd0]
      have := mul_le_mul_of_nonneg_right hqd hlam; linarith [mul_comm q lam, mul_comm d lam]
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith) hq.le
    · have : q * (R - x) = q * R - q * x := by ring
      linarith
  obtain ⟨b1, b2⟩ := mv b hb0 (by linarith)
  obtain ⟨c1, c2⟩ := mv c hc0 hcd
  obtain ⟨d1, d2⟩ := mv d hd0 le_rfl
  have hcx : c * x = b * x + (c - b) * x := by ring
  have hdx : d * x = b * x + (d - b) * x := by ring
  have hℓB : ℓ ≤ lam / B := div_le_div_of_nonneg_left hlam hB (by linarith)
  refine ⟨R, by linarith, by linarith, ?_⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h | h | h
  · rw [h]; exact clear_six 0 (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six (j + t) (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six (j + t + m) (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six (j + t + m') (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six je hje1 hje2

end LRC.SpecN.OrderSixGap
