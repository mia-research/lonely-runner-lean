import LonelyRunner.LRC.Spec.OrderFiveFirstWindowN

/-!
# Order five: cells, pieces and the high-speed lemmas

2026-12-13.  Companion to `docs/n8/lower/ORDER5_LEAN_PLAN_v1.md` (log E1064).

Readings `1 ≤ b ≤ c ≤ d` in units of the slowest, `R = 5t`; a reading `x` is clear at `R` when
`5j + 1 ≤ x R ≤ 5j + 4` for an integer `j`.  Every theorem here concludes

  `∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5)`

(a clear instant in the first window).

* `lonely4` — band witnesses for `b, c, d` at `R ∈ [1, 4]` give loneliness of `{1, b, c, d}`.
* `piece_lonely` — a closed interval `[u, u + w] ⊆ [1, 4]` inside one band of `b` and one band of `c`,
  with `w ≥ 2/d`, contains a clear instant below `4` (via `exists_clear_before`).
* `clear_piece` — a closed interval of length `L ≥ 2ℓ + 2/x` contains a closed sub-interval of length
  `ℓ ≤ 3/x` inside one band of `x`.
* `cell4_recip`, `pair_recip` — the two leaf forms of the certificate trees, in reciprocal
  coordinates `x = 1/b`, `y = 1/c`, `z = 1/d`, where every hypothesis is linear.
* `separated` — `2b ≤ c` with `8/3 ≤ b` or `12 ≤ c`.
* `middle` — `b ≤ c ≤ 2b`, `4 ≤ b`, and `(c − b)(b + 5) ≤ b` or `3b ≤ (c − b)(3b − 10)`: a common
  `(b, c)` piece of length `2/c` at an explicit lap pair.
* `gap_low`, `gap_mid`, `gap_high` — `40 ≤ b`, `8/9 ≤ c − b ≤ 12/11`, split by `e = d − c`
  (`e ≤ 1`, `1 ≤ e ≤ 5`, `e ≥ 5`), each at an explicit lap triple or piece.
* `high_speed` — every `40 ≤ b ≤ c ≤ 2b ≤ …`, `c ≤ d`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveCells

open ConstructionN MomentIterationN OrderFiveWindow OrderFiveFirstWindow

/-- Band witnesses for `b, c, d` at `R ∈ [1, 4]` give loneliness of `{1, b, c, d}`. -/
theorem lonely4 {b c d R : ℝ} (h1 : 1 ≤ R) (h4 : R ≤ 4)
    (hb : ∃ j : ℤ, 5 * j + 1 ≤ b * R ∧ b * R ≤ 5 * j + 4)
    (hc : ∃ j : ℤ, 5 * j + 1 ≤ c * R ∧ c * R ≤ 5 * j + 4)
    (hd : ∃ j : ℤ, 5 * j + 1 ≤ d * R ∧ d * R ≤ 5 * j + 4) :
    Lonely 5 {1, b, c, d} (R / 5) := by
  apply lonely_of_bands
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
  · exact hb
  · exact hc
  · exact hd

/-- A closed piece `[u, u + w] ⊆ [1, 4]` inside band `j` of `b` and band `k` of `c`, with
`w ≥ 2/d`, contains a clear instant of `{1, b, c, d}` below `4`. -/
theorem piece_lonely {b c d u w : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (j k : ℤ)
    (hu : 1 ≤ u) (huw : u + w ≤ 4) (hw : 2 / d ≤ w)
    (hb1 : 5 * j + 1 ≤ b * u) (hb2 : b * (u + w) ≤ 5 * j + 4)
    (hc1 : 5 * k + 1 ≤ c * u) (hc2 : c * (u + w) ≤ 5 * k + 4) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  obtain ⟨R, hR1, hR2, l, hl1, hl2⟩ :=
    exists_clear_before hd (show 2 / d ≤ (u + w) - u by linarith)
  have eb1 := mul_le_mul_of_nonneg_left hR1 hb.le
  have eb2 := mul_le_mul_of_nonneg_left hR2.le hb.le
  have ec1 := mul_le_mul_of_nonneg_left hR1 hc.le
  have ec2 := mul_le_mul_of_nonneg_left hR2.le hc.le
  exact ⟨R, by linarith, by linarith, lonely4 (by linarith) (by linarith)
    ⟨j, by linarith, by linarith⟩ ⟨k, by linarith, by linarith⟩ ⟨l, hl1, hl2⟩⟩

/-- **Clear piece.**  A closed interval `[u, u + L]` with `L ≥ 2ℓ + 2/x` contains a closed
sub-interval `[p, p + ℓ]` inside one band of `x`, when `0 ≤ ℓ` and `x ℓ ≤ 3`. -/
theorem clear_piece {x u L l : ℝ} (hx : 0 < x) (hl0 : 0 ≤ l) (hl3 : x * l ≤ 3)
    (hL : 2 * l + 2 / x ≤ L) :
    ∃ p : ℝ, ∃ j : ℤ, u ≤ p ∧ p + l ≤ u + L ∧ 5 * j + 1 ≤ x * p ∧ x * (p + l) ≤ 5 * j + 4 := by
  set m : ℤ := ⌈(x * u - 4) / 5⌉ with hm
  have hm1 : (x * u - 4) / 5 ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (x * u - 4) / 5 + 1 := Int.ceil_lt_add_one _
  have hxL : 2 * (x * l) + 2 ≤ x * L := by
    have := mul_le_mul_of_nonneg_left hL hx.le
    have e : x * (2 * l + 2 / x) = 2 * (x * l) + 2 := by field_simp
    linarith
  have h2x : 0 < 2 / x := by positivity
  by_cases hA : 5 * (m : ℝ) + 1 ≤ x * u
  · by_cases he : x * (u + l) ≤ 5 * m + 4
    · exact ⟨u, m, le_rfl, by linarith, hA, he⟩
    · refine ⟨(5 * m + 6) / x, m + 1, ?_, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hx]; linarith
      · apply le_of_mul_le_mul_left _ hx
        rw [mul_add, mul_div_cancel₀ _ hx.ne', mul_add]
        nlinarith
      · rw [mul_div_cancel₀ _ hx.ne']; push_cast; linarith
      · rw [mul_add, mul_div_cancel₀ _ hx.ne']; push_cast; linarith
  · refine ⟨(5 * m + 1) / x, m, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hx]; linarith
    · apply le_of_mul_le_mul_left _ hx
      rw [mul_add, mul_div_cancel₀ _ hx.ne', mul_add]
      nlinarith
    · rw [mul_div_cancel₀ _ hx.ne']
    · rw [mul_add, mul_div_cancel₀ _ hx.ne']; linarith

/-- From a band inequality pair in reciprocal form, a band witness for `x⁻¹`. -/
theorem band_inv {x R : ℝ} (hx : 0 < x) (j : ℤ) (h1 : (5 * j + 1) * x ≤ R)
    (h2 : R ≤ (5 * j + 4) * x) : 5 * j + 1 ≤ x⁻¹ * R ∧ x⁻¹ * R ≤ 5 * j + 4 := by
  have hi : 0 < x⁻¹ := inv_pos.mpr hx
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hi.le
    rwa [mul_comm (5 * (j : ℝ) + 1) x, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left h2 hi.le
    rwa [mul_comm (5 * (j : ℝ) + 4) x, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul] at this

/-- **Four-reading cell** in reciprocal coordinates.  The sixteen hypotheses say that every lower
end `1, (5j+1)x, (5k+1)y, (5l+1)z` is at most every upper end `399/100, (5j+4)x, (5k+4)y,
(5l+4)z`; then `R = max` of the lower ends is a clear instant in `[1, 399/100]`. -/
theorem cell4_recip (j k l : ℤ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (_a1 : (1 : ℝ) ≤ 399 / 100) (a2 : 1 ≤ (5 * (j : ℝ) + 4) * x)
    (a3 : 1 ≤ (5 * (k : ℝ) + 4) * y) (a4 : 1 ≤ (5 * (l : ℝ) + 4) * z)
    (b1 : (5 * (j : ℝ) + 1) * x ≤ 399 / 100) (_b2 : (5 * (j : ℝ) + 1) * x ≤ (5 * (j : ℝ) + 4) * x)
    (b3 : (5 * (j : ℝ) + 1) * x ≤ (5 * (k : ℝ) + 4) * y)
    (b4 : (5 * (j : ℝ) + 1) * x ≤ (5 * (l : ℝ) + 4) * z)
    (c1 : (5 * (k : ℝ) + 1) * y ≤ 399 / 100) (c2 : (5 * (k : ℝ) + 1) * y ≤ (5 * (j : ℝ) + 4) * x)
    (_c3 : (5 * (k : ℝ) + 1) * y ≤ (5 * (k : ℝ) + 4) * y)
    (c4 : (5 * (k : ℝ) + 1) * y ≤ (5 * (l : ℝ) + 4) * z)
    (d1 : (5 * (l : ℝ) + 1) * z ≤ 399 / 100) (d2 : (5 * (l : ℝ) + 1) * z ≤ (5 * (j : ℝ) + 4) * x)
    (d3 : (5 * (l : ℝ) + 1) * z ≤ (5 * (k : ℝ) + 4) * y)
    (_d4 : (5 * (l : ℝ) + 1) * z ≤ (5 * (l : ℝ) + 4) * z) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, x⁻¹, y⁻¹, z⁻¹} (R / 5) := by
  set R := max (max 1 ((5 * (j : ℝ) + 1) * x)) (max ((5 * (k : ℝ) + 1) * y) ((5 * (l : ℝ) + 1) * z))
    with hR
  have lo1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have lox : (5 * (j : ℝ) + 1) * x ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have loy : (5 * (k : ℝ) + 1) * y ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have loz : (5 * (l : ℝ) + 1) * z ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have upT : R ≤ 399 / 100 :=
    max_le (max_le (by norm_num) b1) (max_le c1 d1)
  have upx : R ≤ (5 * (j : ℝ) + 4) * x :=
    max_le (max_le a2 (by nlinarith)) (max_le c2 d2)
  have upy : R ≤ (5 * (k : ℝ) + 4) * y :=
    max_le (max_le a3 b3) (max_le (by nlinarith) d3)
  have upz : R ≤ (5 * (l : ℝ) + 4) * z :=
    max_le (max_le a4 b4) (max_le c4 (by nlinarith))
  refine ⟨R, lo1, by linarith, lonely4 lo1 (by linarith) ⟨j, band_inv hx j lox upx⟩
    ⟨k, band_inv hy k loy upy⟩ ⟨l, band_inv hz l loz upz⟩⟩

/-- **Pair cell** in reciprocal coordinates.  The nine hypotheses say that every lower end
`1, (5j+1)x, (5k+1)y` plus `2z` is at most every upper end `4, (5j+4)x, (5k+4)y`; then the common
clear piece of `1, b, c` has length `≥ 2z = 2/d`, and `d` is clear somewhere in it below `4`. -/
theorem pair_recip (j k : ℤ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : 1 + 2 * z ≤ 4) (h2 : 1 + 2 * z ≤ (5 * (j : ℝ) + 4) * x)
    (h3 : 1 + 2 * z ≤ (5 * (k : ℝ) + 4) * y)
    (h4 : (5 * (j : ℝ) + 1) * x + 2 * z ≤ 4)
    (_h5 : (5 * (j : ℝ) + 1) * x + 2 * z ≤ (5 * (j : ℝ) + 4) * x)
    (h6 : (5 * (j : ℝ) + 1) * x + 2 * z ≤ (5 * (k : ℝ) + 4) * y)
    (h7 : (5 * (k : ℝ) + 1) * y + 2 * z ≤ 4)
    (h8 : (5 * (k : ℝ) + 1) * y + 2 * z ≤ (5 * (j : ℝ) + 4) * x)
    (_h9 : (5 * (k : ℝ) + 1) * y + 2 * z ≤ (5 * (k : ℝ) + 4) * y) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, x⁻¹, y⁻¹, z⁻¹} (R / 5) := by
  set u := max (max 1 ((5 * (j : ℝ) + 1) * x)) ((5 * (k : ℝ) + 1) * y) with hu
  have lo1 : 1 ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
  have lox : (5 * (j : ℝ) + 1) * x ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have loy : (5 * (k : ℝ) + 1) * y ≤ u := le_max_right _ _
  have up4 : u ≤ 4 - 2 * z := by
    rw [hu]; exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have upx : u ≤ (5 * (j : ℝ) + 4) * x - 2 * z := by
    rw [hu]; exact max_le (max_le (by linarith) (by nlinarith)) (by linarith)
  have upy : u ≤ (5 * (k : ℝ) + 4) * y - 2 * z := by
    rw [hu]; exact max_le (max_le (by linarith) (by linarith)) (by nlinarith)
  have hzi : 0 < z⁻¹ := inv_pos.mpr hz
  have h2 : 2 / z⁻¹ ≤ (u + 2 * z) - u := by rw [div_inv_eq_mul]; linarith
  obtain ⟨R, hR1, hR2, l, hl1, hl2⟩ := exists_clear_before hzi h2
  exact ⟨R, by linarith, by linarith, lonely4 (by linarith) (by linarith)
    ⟨j, band_inv hx j (by linarith) (by linarith)⟩
    ⟨k, band_inv hy k (by linarith) (by linarith)⟩ ⟨l, hl1, hl2⟩⟩

/-! ## High speeds: explicit laps -/

/-- **Pair piece of length `2/c`.**  Lap `j` of `b` and lap `k` of `c` share a closed piece of length
`2/c` inside `[1, 4]` under four linear conditions; then every `d ≥ c` is clear in it. -/
theorem pair2 {b c d : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hcd : c ≤ d) (j k : ℤ)
    (p1 : b ≤ 5 * j + 1) (p2 : 5 * j + 4 ≤ 4 * b) (p3 : (5 * j + 1) * c ≤ (5 * k + 2) * b)
    (p4 : (5 * k + 3) * b ≤ (5 * j + 4) * c) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hc : 0 < c := by linarith
  have hd : 0 < d := by linarith
  set u := max ((5 * (j : ℝ) + 1) / b) ((5 * (k : ℝ) + 1) / c) with hu
  have lb : (5 * (j : ℝ) + 1) / b ≤ u := le_max_left _ _
  have lc : (5 * (k : ℝ) + 1) / c ≤ u := le_max_right _ _
  have e1 : (5 * (j : ℝ) + 1) / b ≤ (5 * j + 4) / b - 2 / c := by
    have : 2 / c ≤ 3 / b := by rw [div_le_div_iff₀ hc hb]; linarith
    have e : (5 * (j : ℝ) + 4) / b = (5 * j + 1) / b + 3 / b := by ring
    linarith
  have e2 : (5 * (k : ℝ) + 1) / c ≤ (5 * j + 4) / b - 2 / c := by
    have : (5 * (k : ℝ) + 3) / c ≤ (5 * j + 4) / b := by rw [div_le_div_iff₀ hc hb]; linarith
    have e : (5 * (k : ℝ) + 3) / c = (5 * k + 1) / c + 2 / c := by ring
    linarith
  have e3 : (5 * (j : ℝ) + 1) / b ≤ (5 * k + 2) / c := by rw [div_le_div_iff₀ hb hc]; linarith
  have e4 : (5 * (k : ℝ) + 1) / c ≤ (5 * k + 2) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  have uB : u + 2 / c ≤ (5 * j + 4) / b := by
    have : u ≤ (5 * j + 4) / b - 2 / c := by rw [hu]; exact max_le e1 e2
    linarith
  have uC : u ≤ (5 * k + 2) / c := by rw [hu]; exact max_le e3 e4
  have h4 : (5 * (j : ℝ) + 4) / b ≤ 4 := by rw [div_le_iff₀ hb]; linarith
  have h1 : 1 ≤ (5 * (j : ℝ) + 1) / b := by rw [le_div_iff₀ hb]; linarith
  refine piece_lonely hb hc hd j k (le_trans h1 lb) (by linarith)
    (div_le_div_of_nonneg_left (by norm_num) hc hcd) ?_ ?_ ?_ ?_
  · have := mul_le_mul_of_nonneg_left lb hb.le
    rwa [mul_div_cancel₀ _ hb.ne'] at this
  · have := mul_le_mul_of_nonneg_left uB hb.le
    rwa [mul_div_cancel₀ _ hb.ne'] at this
  · have := mul_le_mul_of_nonneg_left lc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  · have h' : u + 2 / c ≤ (5 * k + 4) / c := by
      have e : (5 * (k : ℝ) + 4) / c = (5 * k + 2) / c + 2 / c := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h' hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this

/-- Second step of a nesting: a piece `[p, p + l]` of `1, b` with `l ≥ 6/c` holds a piece of
length `2/c` for `c`, hence a clear instant for every `d ≥ c`. -/
theorem two_step {b c d p l : ℝ} (j : ℤ) (hb : 0 < b) (hc : 0 < c) (hcd : c ≤ d)
    (hp1 : 1 ≤ p) (hp4 : p + l ≤ 4) (hj1 : 5 * j + 1 ≤ b * p) (hj2 : b * (p + l) ≤ 5 * j + 4)
    (hl : 6 / c ≤ l) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hd : 0 < d := by linarith
  obtain ⟨q, k, hq1, hq2, hk1, hk2⟩ := clear_piece (x := c) (u := p) (L := l) (l := 2 / c) hc
    (by positivity) (by rw [mul_div_cancel₀ _ hc.ne']; norm_num)
    (by have : 2 * (2 / c) + 2 / c = 6 / c := by ring
        linarith)
  have eb1 := mul_le_mul_of_nonneg_left hq1 hb.le
  have eb2 := mul_le_mul_of_nonneg_left hq2 hb.le
  exact piece_lonely hb hc hd j k (by linarith) (by linarith)
    (div_le_div_of_nonneg_left (by norm_num) hc hcd) (by linarith) (by linarith) hk1 hk2

/-- **Separated pair.**  `2b ≤ c` with `8/3 ≤ b` or `12 ≤ c`: nest a band of `b` in `[1, 4]`, then a
piece of length `2/c` of `c` in it. -/
theorem separated {b c d : ℝ} (hb : 1 ≤ b) (hbc : 2 * b ≤ c) (hcd : c ≤ d)
    (h : 8 / 3 ≤ b ∨ 12 ≤ c) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  have hc : 0 < c := by linarith
  by_cases h83 : 8 / 3 ≤ b
  · obtain ⟨p, j, hp1, hp2, hj1, hj2⟩ := clear_piece (x := b) (u := 1) (L := 3) (l := 3 / b) hb0
      (by positivity) (by rw [mul_div_cancel₀ _ hb0.ne'])
      (by have : 2 * (3 / b) + 2 / b = 8 / b := by ring
          rw [this, div_le_iff₀ hb0]; linarith)
    exact two_step j hb0 hc hcd hp1 (by linarith) hj1 hj2
      (by rw [div_le_div_iff₀ hc hb0]; linarith)
  · have h12 : 12 ≤ c := h.resolve_left h83
    obtain ⟨p, j, hp1, hp2, hj1, hj2⟩ := clear_piece (x := b) (u := 1) (L := 3) (l := 1 / 2) hb0
      (by norm_num) (by linarith)
      (by have : 2 / b ≤ 2 := by rw [div_le_iff₀ hb0]; linarith
          linarith)
    exact two_step j hb0 hc hcd hp1 (by linarith) hj1 hj2
      (by rw [div_le_iff₀ hc]; linarith)

/-- **Middle ratio.**  `4 ≤ b ≤ c ≤ 2b` with `D = c − b` satisfying `D (b + 5) ≤ b` or
`3b ≤ D (3b − 10)`: with `m = ⌈((b + 5) D / b − 1)/5⌉` and `j = ⌈max (b − 1) ((5m − 1) b / D − 4) / 5⌉`
(`j = ⌈(b − 1)/5⌉`, `m = 0` in the first case), laps `j` of `b` and `j + m` of `c` share a piece of
length `2/c`. -/
theorem middle {b c d : ℝ} (hb : 4 ≤ b) (hbc : b ≤ c) (hc2 : c ≤ 2 * b) (hcd : c ≤ d)
    (h : (c - b) * (b + 5) ≤ b ∨ 3 * b ≤ (c - b) * (3 * b - 10)) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  rcases h with h | h
  · set j : ℤ := ⌈(b - 1) / 5⌉ with hj
    have hj1 : (b - 1) / 5 ≤ j := Int.le_ceil _
    have hj2 : (j : ℝ) < (b - 1) / 5 + 1 := Int.ceil_lt_add_one _
    have hj0 : (0 : ℝ) ≤ 5 * j + 1 := by linarith
    have hj5 : (5 * (j : ℝ) + 1) ≤ b + 5 := by linarith
    refine pair2 hb0 hbc hcd j j (by linarith) (by linarith) ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_right hj5 (sub_nonneg.2 hbc)]
    · nlinarith [mul_le_mul_of_nonneg_left hbc (show (0 : ℝ) ≤ 5 * j + 4 by linarith)]
  · set D := c - b with hD
    have hD0 : 0 < D := by nlinarith
    have hDb : D ≤ b := by linarith
    set m : ℤ := ⌈((b + 5) * D / b - 1) / 5⌉ with hm
    have hm1 : ((b + 5) * D / b - 1) / 5 ≤ m := Int.le_ceil _
    have hm2 : (m : ℝ) < ((b + 5) * D / b - 1) / 5 + 1 := Int.ceil_lt_add_one _
    have hm1' : (b + 5) * D ≤ (5 * m + 1) * b := by
      have : (b + 5) * D / b ≤ 5 * m + 1 := by linarith
      rwa [div_le_iff₀ hb0] at this
    have hm2' : (5 * m - 4) * b < (b + 5) * D := by
      have : 5 * (m : ℝ) - 4 < (b + 5) * D / b := by linarith
      rwa [lt_div_iff₀ hb0] at this
    set j : ℤ := ⌈max (b - 1) ((5 * m - 1) * b / D - 4) / 5⌉ with hj
    have hj1 : max (b - 1) ((5 * m - 1) * b / D - 4) / 5 ≤ j := Int.le_ceil _
    have hj2 : (j : ℝ) < max (b - 1) ((5 * m - 1) * b / D - 4) / 5 + 1 := Int.ceil_lt_add_one _
    have hjb : b - 1 ≤ 5 * j := by
      have := le_max_left (b - 1) ((5 * m - 1) * b / D - 4); linarith
    have hjm : (5 * m - 1) * b ≤ (5 * j + 4) * D := by
      have := le_max_right (b - 1) ((5 * m - 1) * b / D - 4)
      have h' : (5 * m - 1) * b / D ≤ 5 * j + 4 := by linarith
      rwa [div_le_iff₀ hD0] at h'
    have hj0 : (0 : ℝ) ≤ 5 * j + 1 := by linarith
    -- the upper bound on `j`, in two cases
    have hcase : (5 * (j : ℝ) + 1) * D ≤ (5 * m + 1) * b ∧ 5 * (j : ℝ) + 4 ≤ 4 * b := by
      rcases le_total (b - 1) ((5 * m - 1) * b / D - 4) with hmx | hmx
      · rw [max_eq_right hmx] at hj2
        have h5 : 5 * (j : ℝ) < (5 * m - 1) * b / D + 1 := by linarith
        have h5' : 5 * (j : ℝ) * D < (5 * m - 1) * b + D := by
          have := (lt_div_iff₀ hD0).1 (show 5 * (j : ℝ) - 1 < (5 * m - 1) * b / D by linarith)
          linarith
        refine ⟨by nlinarith, ?_⟩
        by_contra hcon
        have hcon := not_le.mp hcon
        nlinarith [mul_pos hD0 (sub_pos.2 hcon)]
      · rw [max_eq_left hmx] at hj2
        have h5 : 5 * (j : ℝ) + 1 < b + 5 := by linarith
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h5.le hD0.le], by linarith⟩
    refine pair2 hb0 hbc hcd j (j + m) (by linarith) hcase.2 ?_ ?_
    · push_cast; nlinarith [hcase.1]
    · push_cast; nlinarith [hjm]

/-- **Gap, `d ≤ c + 1`.**  `40 ≤ b`, `8/9 ≤ c − b ≤ 12/11`: all three readings are clear at the start
of lap `J₀ = ⌈(b − 1)/5⌉` of `b`, `R = (5J₀ + 1)/b`. -/
theorem gap_low {b c d : ℝ} (hb : 40 ≤ b) (hD1 : 8 / 9 ≤ c - b) (hD2 : c - b ≤ 12 / 11)
    (hcd : c ≤ d) (he : d ≤ c + 1) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  set J : ℤ := ⌈(b - 1) / 5⌉ with hJ
  have hJ1 : (b - 1) / 5 ≤ J := Int.le_ceil _
  have hJ2 : (J : ℝ) < (b - 1) / 5 + 1 := Int.ceil_lt_add_one _
  have hJ5 : 5 * (J : ℝ) + 1 ≤ b + 5 := by linarith
  have hJ0 : (0 : ℝ) ≤ 5 * J + 1 := by linarith
  have hR1 : 1 ≤ (5 * (J : ℝ) + 1) / b := by rw [le_div_iff₀ hb0]; linarith
  have hR4 : (5 * (J : ℝ) + 1) / b < 4 := by rw [div_lt_iff₀ hb0]; linarith
  -- a reading `x` with `b ≤ x ≤ b + 23/11` is clear at `R` in lap `J`
  have key : ∀ x : ℝ, b ≤ x → x - b ≤ 23 / 11 →
      5 * J + 1 ≤ x * ((5 * (J : ℝ) + 1) / b) ∧ x * ((5 * (J : ℝ) + 1) / b) ≤ 5 * J + 4 := by
    intro x hx1 hx2
    rw [mul_div_assoc', le_div_iff₀ hb0, div_le_iff₀ hb0]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hJ5 (sub_nonneg.2 hx1),
        mul_le_mul_of_nonneg_left hx2 (show (0 : ℝ) ≤ b + 5 by linarith)]
  exact ⟨_, hR1, hR4, lonely4 hR1 hR4.le ⟨J, key b le_rfl (by norm_num)⟩
    ⟨J, key c (by linarith) (by linarith)⟩ ⟨J, key d (by linarith) (by linarith)⟩⟩

/-- **Gap, `c + 1 ≤ d ≤ c + 5`.**  Laps `J'` of `b` and `c`, lap `J' + 1` of `d`, with
`J' = ⌈max (b − 1) (2c/(d − c) − 4) / 5⌉`, at `R = max ((5J' + 1)/b) ((5J' + 6)/d)`. -/
theorem gap_mid {b c d : ℝ} (hb : 40 ≤ b) (hD1 : 8 / 9 ≤ c - b) (hD2 : c - b ≤ 12 / 11)
    (he1 : c + 1 ≤ d) (he5 : d ≤ c + 5) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < d - c := by linarith
  set J : ℤ := ⌈max (b - 1) (2 * c / (d - c) - 4) / 5⌉ with hJ
  have hJ1 : max (b - 1) (2 * c / (d - c) - 4) / 5 ≤ J := Int.le_ceil _
  have hJ2 : (J : ℝ) < max (b - 1) (2 * c / (d - c) - 4) / 5 + 1 := Int.ceil_lt_add_one _
  have hJb : b - 1 ≤ 5 * J := by
    have := le_max_left (b - 1) (2 * c / (d - c) - 4); linarith
  have K3 : 2 * c ≤ (5 * J + 4) * (d - c) := by
    have := le_max_right (b - 1) (2 * c / (d - c) - 4)
    have h' : 2 * c / (d - c) ≤ 5 * J + 4 := by linarith
    rwa [div_le_iff₀ he0] at h'
  have hJ0 : (0 : ℝ) ≤ 5 * J + 1 := by linarith
  -- upper bounds on `J`
  have K : (5 * (J : ℝ) + 1) * (c - b) ≤ 3 * b ∧ (5 * (J : ℝ) + 1) * (d - b) ≤ 8 * b ∧
      5 * (J : ℝ) + 1 < 4 * b ∧ 5 * (J : ℝ) + 6 < 4 * d := by
    rcases le_total (b - 1) (2 * c / (d - c) - 4) with hmx | hmx
    · rw [max_eq_right hmx] at hJ2
      have h5 : 5 * (J : ℝ) * (d - c) < 2 * c + (d - c) := by
        have := (lt_div_iff₀ he0).1 (show 5 * (J : ℝ) - 1 < 2 * c / (d - c) by linarith)
        linarith
      have h6 : 5 * (J : ℝ) < 2 * c + 1 := by
        by_contra hcon
        have hcon := not_lt.mp hcon
        nlinarith [mul_le_mul_of_nonneg_right hcon he0.le]
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · nlinarith [mul_le_mul_of_nonneg_right (show 5 * (J : ℝ) + 1 ≤ 2 * c + 2 by linarith)
          (show (0 : ℝ) ≤ c - b by linarith),
          mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 2 * c + 2 by linarith)]
      · have hdb : d - b = (c - b) + (d - c) := by ring
        nlinarith [mul_le_mul_of_nonneg_right (show 5 * (J : ℝ) + 1 ≤ 2 * c + 2 by linarith)
          (show (0 : ℝ) ≤ c - b by linarith),
          mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 2 * c + 2 by linarith)]
    · rw [max_eq_left hmx] at hJ2
      have h5 : 5 * (J : ℝ) + 1 ≤ b + 5 := by linarith
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · nlinarith [mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ c - b by linarith),
          mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ b + 5 by linarith)]
      · nlinarith [mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ d - b by linarith),
          mul_le_mul_of_nonneg_left (show d - b ≤ 12 / 11 + 5 by linarith)
            (show (0 : ℝ) ≤ b + 5 by linarith)]
  obtain ⟨K1, K2, K4, K5⟩ := K
  set R := max ((5 * (J : ℝ) + 1) / b) ((5 * (J : ℝ) + 6) / d) with hR
  have lb : (5 * (J : ℝ) + 1) / b ≤ R := le_max_left _ _
  have ld : (5 * (J : ℝ) + 6) / d ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := le_trans (by rw [le_div_iff₀ hb0]; linarith) lb
  have hR4 : R < 4 := by
    rw [hR]
    exact max_lt (by rw [div_lt_iff₀ hb0]; linarith) (by rw [div_lt_iff₀ hd0]; linarith)
  -- cross inequalities
  have x1 : (5 * (J : ℝ) + 6) * b ≤ (5 * J + 4) * d := by nlinarith
  have x2 : (5 * (J : ℝ) + 6) * c ≤ (5 * J + 4) * d := by nlinarith
  have upb : R ≤ (5 * (J : ℝ) + 4) / b := by
    rw [hR]
    exact max_le (div_le_div_of_nonneg_right (by linarith) hb0.le)
      (by rw [div_le_div_iff₀ hd0 hb0]; linarith)
  have upc : R ≤ (5 * (J : ℝ) + 4) / c := by
    rw [hR]
    exact max_le (by rw [div_le_div_iff₀ hb0 hc0]; nlinarith)
      (by rw [div_le_div_iff₀ hd0 hc0]; linarith)
  have upd : R ≤ (5 * (J : ℝ) + 9) / d := by
    rw [hR]
    exact max_le (by rw [div_le_div_iff₀ hb0 hd0]; nlinarith)
      (div_le_div_of_nonneg_right (by linarith) hd0.le)
  have mb1 := mul_le_mul_of_nonneg_left lb hb0.le
  have mb2 := mul_le_mul_of_nonneg_left upb hb0.le
  have mc1 := mul_le_mul_of_nonneg_left lb hc0.le
  have mc2 := mul_le_mul_of_nonneg_left upc hc0.le
  have md1 := mul_le_mul_of_nonneg_left ld hd0.le
  have md2 := mul_le_mul_of_nonneg_left upd hd0.le
  rw [mul_div_cancel₀ _ hb0.ne'] at mb1 mb2
  rw [mul_div_cancel₀ _ hc0.ne'] at mc2
  rw [mul_div_cancel₀ _ hd0.ne'] at md1 md2
  have mc1' : 5 * (J : ℝ) + 1 ≤ c * R := by
    have : 5 * (J : ℝ) + 1 ≤ c * ((5 * J + 1) / b) := by
      rw [mul_div_assoc', le_div_iff₀ hb0]; nlinarith
    linarith
  exact ⟨R, hR1, hR4, lonely4 hR1 hR4.le ⟨J, mb1, mb2⟩ ⟨J, mc1', mc2⟩
    ⟨J + 1, by push_cast; linarith, by push_cast; linarith⟩⟩

/-- **Gap, `d ≥ c + 5`.**  A piece of length `2/(c + 5) ≥ 2/d`: at lap `J₀` of `b` and `c` when
`c − b ≤ 1`, at lap `J₁ = ⌊(4b − 4)/5⌋` of `b` and `J₁ + 1` of `c` when `c − b ≥ 1`. -/
theorem gap_high {b c d : ℝ} (hb : 40 ≤ b) (hD1 : 8 / 9 ≤ c - b) (hD2 : c - b ≤ 12 / 11)
    (he : c + 5 ≤ d) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hc5 : 0 < c + 5 := by linarith
  have hw : 2 / d ≤ 2 / (c + 5) := div_le_div_of_nonneg_left (by norm_num) hc5 he
  rcases le_total (c - b) 1 with hD | hD
  · set J : ℤ := ⌈(b - 1) / 5⌉ with hJ
    have hJ1 : (b - 1) / 5 ≤ J := Int.le_ceil _
    have hJ2 : (J : ℝ) < (b - 1) / 5 + 1 := Int.ceil_lt_add_one _
    have hJ5 : 5 * (J : ℝ) + 1 ≤ b + 5 := by linarith
    have hJ0 : (0 : ℝ) ≤ 5 * J + 1 := by linarith
    have hA : (5 * (J : ℝ) + 1) * (c - b) ≤ b + 5 := by
      nlinarith [mul_le_mul_of_nonneg_left hD hJ0]
    have hb2 : b * ((5 * (J : ℝ) + 1) / b + 2 / (c + 5)) ≤ 5 * J + 4 := by
      rw [mul_add, mul_div_cancel₀ _ hb0.ne']
      have : b * (2 / (c + 5)) ≤ 3 := by rw [mul_div_assoc', div_le_iff₀ hc5]; nlinarith
      linarith
    refine piece_lonely hb0 hc0 hd0 J J (by rw [le_div_iff₀ hb0]; linarith) ?_ hw
      (by rw [mul_div_cancel₀ _ hb0.ne']) hb2 ?_ ?_
    · have : b * ((5 * (J : ℝ) + 1) / b + 2 / (c + 5)) ≤ b * 4 := by linarith
      exact le_of_mul_le_mul_left this hb0
    · rw [mul_div_assoc', le_div_iff₀ hb0]; nlinarith
    · rw [div_add_div _ _ hb0.ne' hc5.ne', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hA hc5.le]
  · set J : ℤ := ⌊(4 * b - 4) / 5⌋ with hJ
    have hJ1 : (J : ℝ) ≤ (4 * b - 4) / 5 := Int.floor_le _
    have hJ2 : (4 * b - 4) / 5 < J + 1 := Int.lt_floor_add_one _
    have hJ0 : (0 : ℝ) ≤ 5 * J + 4 := by linarith
    have hB : 4 * b - 5 ≤ (5 * (J : ℝ) + 4) * (c - b) := by
      nlinarith [mul_le_mul_of_nonneg_left hD hJ0]
    have hb2 : b * ((5 * (J : ℝ) + 6) / c + 2 / (c + 5)) ≤ 5 * J + 4 := by
      rw [div_add_div _ _ hc0.ne' hc5.ne', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hB hc5.le]
    refine piece_lonely hb0 hc0 hd0 J (J + 1) (by rw [le_div_iff₀ hc0]; linarith) ?_ hw ?_ hb2
      ?_ ?_
    · have : b * ((5 * (J : ℝ) + 6) / c + 2 / (c + 5)) ≤ b * 4 := by linarith
      exact le_of_mul_le_mul_left this hb0
    · rw [mul_div_assoc', le_div_iff₀ hc0]
      nlinarith [mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 5 * J + 1 by linarith)]
    · rw [mul_div_cancel₀ _ hc0.ne']; push_cast; linarith
    · rw [mul_add, mul_div_cancel₀ _ hc0.ne']
      have : c * (2 / (c + 5)) ≤ 3 := by rw [mul_div_assoc', div_le_iff₀ hc5]; nlinarith
      push_cast; linarith

/-- **High speeds.**  Every `40 ≤ b ≤ c ≤ 2b`, `c ≤ d` has a clear instant in `[1, 4)`. -/
theorem high_speed {b c d : ℝ} (hb : 40 ≤ b) (hbc : b ≤ c) (hc2 : c ≤ 2 * b) (hcd : c ≤ d) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  by_cases h1 : (c - b) * (b + 5) ≤ b
  · exact middle (by linarith) hbc hc2 hcd (Or.inl h1)
  by_cases h2 : 3 * b ≤ (c - b) * (3 * b - 10)
  · exact middle (by linarith) hbc hc2 hcd (Or.inr h2)
  have h1 := not_le.mp h1
  have h2 := not_le.mp h2
  have hD1 : 8 / 9 ≤ c - b := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon.le (show (0 : ℝ) ≤ b + 5 by linarith)]
  have hD2 : c - b ≤ 12 / 11 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon.le (show (0 : ℝ) ≤ 3 * b - 10 by linarith)]
  rcases le_total d (c + 1) with he | he
  · exact gap_low hb hD1 hD2 hcd he
  rcases le_total d (c + 5) with he' | he'
  · exact gap_mid hb hD1 hD2 he he'
  · exact gap_high hb hD1 hD2 he'

end LRC.SpecN.OrderFiveCells
