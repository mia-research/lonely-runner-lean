import LonelyRunner.LRC.Spec.OrderSixChainN

/-!
# Order six: the `middle` box lemma (bounded offsets, high speed)

Order-six model (RULES v6 rule 3: a lower-order study case, not an order-eight step).
Readings `1 ≤ b ≤ c ≤ d ≤ e`, with offsets `c - b ∈ [p₀, p₁]`, `d - b ∈ [D₀, D₁]`.

`middle_box`: given a target `S`, a `b`-phase `φ ∈ [1, 3]` and laps `m, m'` satisfying four
linear conditions at `S` and `S + 6/B`, every `b ≥ B` has a lonely instant `R ∈ [1, 5)`.
The instant `R₀ = (6j + φ)/b` with `j = ⌈(bS - φ)/6⌉` lies in `[S, S + 6/B)`; on
`[R₀, R₀ + 2/d]` the readings `b, c, d` are clear in laps `j, j + m, j + m'` (each phase starts in
`[1, 3]` and moves by at most `2`), and `e` has a clear instant there because `2/e ≤ 2/d`.

The box numbers are the hypotheses; a box cover is a list of instances checked by `norm_num`.
-/

namespace LRC.SpecN.OrderSixMiddle

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual
  OrderSixLift OrderSixChain

/-- The rectangle of offsets `(c - b, d - b)` left unresolved by the box cover at `b ≥ 1000`
(bounding rectangle of the unresolved boxes of `order6_middle_cover_v1`). -/
def MidGap (p D : ℝ) : Prop := 21 / 32 ≤ p ∧ p ≤ 69 / 32 ∧ 127 / 64 ≤ D ∧ D ≤ 103 / 32

/-- One box of the `middle` cover. -/
theorem middle_box {b c d e B S φ p₀ p₁ D₀ D₁ : ℝ} {m m' : ℤ}
    (hB : 0 < B) (hbB : B ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hp₀ : 0 ≤ p₀) (hpl : p₀ ≤ c - b) (hpu : c - b ≤ p₁)
    (hD₀ : 0 ≤ D₀) (hDl : D₀ ≤ d - b) (hDu : d - b ≤ D₁)
    (hS1 : 1 ≤ S) (hS5 : S + 8 / B ≤ 5) (hφ1 : 1 ≤ φ) (hφ3 : φ ≤ 3)
    (hm1 : 6 * (m : ℝ) + 1 - φ ≤ p₀ * S) (hm2 : p₁ * (S + 6 / B) ≤ 6 * (m : ℝ) + 3 - φ)
    (hn1 : 6 * (m' : ℝ) + 1 - φ ≤ D₀ * S) (hn2 : D₁ * (S + 6 / B) ≤ 6 * (m' : ℝ) + 3 - φ) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  set j : ℤ := ⌈(b * S - φ) / 6⌉ with hjdef
  have hj1 : (b * S - φ) / 6 ≤ (j : ℝ) := Int.le_ceil _
  have hj2 : (j : ℝ) < (b * S - φ) / 6 + 1 := Int.ceil_lt_add_one _
  set R₀ : ℝ := (6 * (j : ℝ) + φ) / b with hR₀
  have hbR₀ : b * R₀ = 6 * (j : ℝ) + φ := by rw [hR₀]; field_simp
  have hSR : S ≤ R₀ := by
    rw [hR₀, le_div_iff₀ hb0]; linarith
  have hRS : R₀ < S + 6 / B := by
    have h6 : 6 / b ≤ 6 / B := div_le_div_of_nonneg_left (by norm_num) hB hbB
    have : R₀ < S + 6 / b := by
      rw [hR₀, div_lt_iff₀ hb0, add_mul, div_mul_cancel₀ _ hb0.ne']; linarith
    linarith
  have hR₀0 : 0 ≤ R₀ := by linarith
  -- offsets at `R₀`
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
  -- the window `[R₀, R₀ + 2/d]`
  have hbd : b * (2 / d) ≤ 2 := by rw [mul_div_assoc', div_le_iff₀ hd0]; linarith
  have hcd2 : c * (2 / d) ≤ 2 := by rw [mul_div_assoc', div_le_iff₀ hd0]; linarith
  have hdd : d * (2 / d) = 2 := by field_simp
  have h2d : 2 / d ≤ 2 / B := div_le_div_of_nonneg_left (by norm_num) hB (by linarith)
  have h86 : 6 / B + 2 / B = 8 / B := by ring
  obtain ⟨R, hR1, hR2, k, hk1, hk2⟩ :=
    exists_clear_before_six he0 (u := R₀) (v := R₀ + 2 / d)
      (by rw [show R₀ + 2 / d - R₀ = 2 / d by ring]
          exact div_le_div_of_nonneg_left (by norm_num) hd0 hde)
  have hRd : R - R₀ ≤ 2 / d := by linarith
  have hR0 : 0 ≤ R - R₀ := by linarith
  have hbm : b * R ≤ b * R₀ + 2 := by
    have := mul_le_mul_of_nonneg_left hRd hb0.le
    rw [show b * (R - R₀) = b * R - b * R₀ by ring] at this; linarith
  have hcm : c * R ≤ c * R₀ + 2 := by
    have := mul_le_mul_of_nonneg_left hRd hc0.le
    rw [show c * (R - R₀) = c * R - c * R₀ by ring] at this; linarith
  have hdm : d * R ≤ d * R₀ + 2 := by
    have := mul_le_mul_of_nonneg_left hRd hd0.le
    rw [show d * (R - R₀) = d * R - d * R₀ by ring] at this; linarith
  have hbl : b * R₀ ≤ b * R := mul_le_mul_of_nonneg_left hR1 hb0.le
  have hcl : c * R₀ ≤ c * R := mul_le_mul_of_nonneg_left hR1 hc0.le
  have hdl : d * R₀ ≤ d * R := mul_le_mul_of_nonneg_left hR1 hd0.le
  have hcR₀ : c * R₀ = b * R₀ + (c - b) * R₀ := by ring
  have hdR₀ : d * R₀ = b * R₀ + (d - b) * R₀ := by ring
  refine ⟨R, by linarith, by linarith, ?_⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h | h | h
  · rw [h]; exact clear_six 0 (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six j (by linarith) (by linarith)
  · rw [h]; exact clear_six (j + m) (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six (j + m') (by push_cast; linarith) (by push_cast; linarith)
  · rw [h]; exact clear_six k hk1 hk2

end LRC.SpecN.OrderSixMiddle
