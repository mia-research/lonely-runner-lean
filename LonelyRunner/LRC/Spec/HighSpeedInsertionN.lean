import LonelyRunner.LRC.Spec.ArrangementGridN
import LonelyRunner.LRC.Spec.OrderSevenNativeN

/-!
# High-speed insertion (E1080)

A core of readings with a common time `t₀` at the stronger threshold `1/(n−1)`, plus one reading
`b ≥ (n−1)·A` (`A` bounds the core readings): the nearer edge of `b`'s band around `t₀` is within
`1/(n b) ≤ 1/(n(n−1)A)` of `t₀`, and every core reading loses at most `1/(n(n−1))` of phase there,
which is the margin `1/(n−1) − 1/n`.  So all readings are clear at `1/n` there.  (Colleague note of
2026-12-13, §1; the argument is the Lipschitz bound `circDist_sub_abs_le`.)

Consequence: order `n − 1` gives order `n` on every reading set whose largest reading is at least
`n − 1` times every other.  With native order seven this is a region of the order-eight target.
-/

namespace LRC.SpecN.HighSpeedInsertion

open MomentIterationN LRC.SpecN LRC.SpecN.ArrangementGrid

theorem circDist_inv_nat {n : ℕ} (hn : 2 ≤ n) : circDist ((n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  exact circDist_one_eighth

/-- **The insertion lemma.** -/
theorem insertion (n : ℕ) (hn : 3 ≤ n) (core : Finset ℝ) (hpos : ∀ a ∈ core, 0 < a)
    {A : ℝ} (hA0 : 0 < A) (hA : ∀ a ∈ core, a ≤ A) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcore : ∀ a ∈ core, ((n : ℝ) - 1)⁻¹ ≤ circDist (a * t₀)) {b : ℝ}
    (hb : ((n : ℝ) - 1) * A ≤ b) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ core, (n : ℝ)⁻¹ ≤ circDist (a * t)) ∧
      (n : ℝ)⁻¹ ≤ circDist (b * t) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hn1 hA0) hb
  have hcd : circDist (((n : ℝ))⁻¹) = (n : ℝ)⁻¹ := circDist_inv_nat (by omega)
  -- the core stays clear at `1/n` within `1/(n b)` of `t₀`
  have keep : ∀ t, |t - t₀| ≤ 1 / (n * b) → ∀ a ∈ core, (n : ℝ)⁻¹ ≤ circDist (a * t) := by
    intro t ht a ha
    have h1 := circDist_sub_abs_le (a * t₀) (a * (t - t₀))
    rw [show a * t₀ + a * (t - t₀) = a * t by ring] at h1
    have hae : |a * (t - t₀)| ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_pos (hpos a ha)]
      have h2 : a * |t - t₀| ≤ A * (1 / (n * b)) :=
        mul_le_mul (hA a ha) ht (abs_nonneg _) hA0.le
      have h3 : A * (1 / (n * b)) ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
        rw [show ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = 1 / (n * ((n : ℝ) - 1)) by field_simp; ring]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    linarith [hcore a ha]
  by_cases hbt : (n : ℝ)⁻¹ ≤ circDist (b * t₀)
  · exact ⟨t₀, ht₀, keep t₀ (by simp only [sub_self, abs_zero]; positivity), hbt⟩
  push Not at hbt
  set x := b * t₀ with hx
  have hx0 : 0 < x := mul_pos hb0 ht₀
  have hfl : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx0.le
  have hfr := Int.floor_le x
  have hf := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have hfx : Int.fract x = x - ⌊x⌋ := rfl
  have hninv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have hnb : (n : ℝ) * b ≠ 0 := by positivity
  -- a move of `e` in phase of `b` is a move of `e / b` in time
  have hstep : ∀ y e : ℝ, y = x + e → y / b - t₀ = e / b := by
    intro y e hy; rw [hy, hx]; field_simp; ring
  have hsmall : ∀ e : ℝ, |e| ≤ (n : ℝ)⁻¹ → |e / b| ≤ 1 / (n * b) := by
    intro e he; rw [abs_div, abs_of_pos hb0, div_le_div_iff₀ hb0 (by positivity)]
    have h1 : |e| * n ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    nlinarith [abs_nonneg e]
  unfold circDist at hbt
  rcases lt_or_ge (Int.fract x) (n : ℝ)⁻¹ with hlow | hhigh
  · -- left of the band's right edge: move right to `⌊x⌋ + 1/n`
    refine ⟨((⌊x⌋ : ℝ) + (n : ℝ)⁻¹) / b, by positivity, keep _ ?_, ?_⟩
    · rw [hstep _ ((n : ℝ)⁻¹ - Int.fract x) (by rw [hfx]; ring)]
      exact hsmall _ (by rw [abs_le]; constructor <;> linarith)
    · rw [show b * (((⌊x⌋ : ℝ) + (n : ℝ)⁻¹) / b) = (n : ℝ)⁻¹ + (⌊x⌋ : ℤ) by field_simp; ring,
        circDist_add_int_ag, hcd]
  · -- right of the band's left edge: `1 - fract x < 1/n`; move left to `⌊x⌋ + 1 - 1/n`
    have hhi : 1 - Int.fract x < (n : ℝ)⁻¹ := by
      rcases min_lt_iff.mp hbt with h | h
      · exact absurd h (not_lt.mpr hhigh)
      · exact h
    refine ⟨((⌊x⌋ : ℝ) + 1 - (n : ℝ)⁻¹) / b, by apply div_pos _ hb0; linarith, keep _ ?_, ?_⟩
    · rw [hstep _ (1 - (n : ℝ)⁻¹ - Int.fract x) (by rw [hfx]; ring)]
      exact hsmall _ (by rw [abs_le]; constructor <;> linarith)
    · rw [show b * (((⌊x⌋ : ℝ) + 1 - (n : ℝ)⁻¹) / b) = -(n : ℝ)⁻¹ + ((⌊x⌋ + 1 : ℤ) : ℝ) by
          push_cast; field_simp; ring, circDist_add_int_ag, circDist_neg_ag, hcd]

/-- **Order `n − 1` gives order `n` on the high-speed tail.**  If every set of at most `n − 2`
positive readings is lonely at `1/(n−1)`, then a set of at most `n − 1` positive readings whose
member `b` is at least `n − 1` times every other member is lonely at `1/n`. -/
theorem high_speed_tail {n : ℕ} (hn : 3 ≤ n) (hprev : ExistenceAtN (n - 1)) (ds : Finset ℝ)
    (hpos : ∀ d ∈ ds, 0 < d) (hcard : ds.card ≤ n - 1) {b : ℝ} (hbm : b ∈ ds) {A : ℝ}
    (hA0 : 0 < A) (hA : ∀ a ∈ ds, a ≠ b → a ≤ A) (hb : ((n : ℝ) - 1) * A ≤ b) :
    ∃ s : ℝ, 0 < s ∧ Lonely n ds s := by
  have hc : (ds.erase b).card ≤ n - 1 - 1 := by
    rw [Finset.card_erase_of_mem hbm]; omega
  obtain ⟨t₀, ht₀, hl⟩ := hprev (ds.erase b) (fun d hd => hpos d (Finset.mem_of_mem_erase hd)) hc
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  obtain ⟨t, ht, hcore, hbt⟩ := insertion n hn (ds.erase b)
    (fun d hd => hpos d (Finset.mem_of_mem_erase hd)) hA0
    (fun a ha => hA a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)) ht₀
    (fun a ha => by have := hl a ha; rwa [hcast] at this) hb
  refine ⟨t, ht, fun d hd => ?_⟩
  by_cases hdb : d = b
  · rw [hdb]; exact hbt
  · exact hcore d (Finset.mem_erase.mpr ⟨hdb, hd⟩)

/-- **Order eight, high-speed tail** (native order seven).  Every set of at most seven positive
readings whose largest member is at least seven times every other member is lonely at `1/8`. -/
theorem existence8_high_speed_tail (ds : Finset ℝ) (hpos : ∀ d ∈ ds, 0 < d) (hcard : ds.card ≤ 7)
    {b : ℝ} (hbm : b ∈ ds) {A : ℝ} (hA0 : 0 < A) (hA : ∀ a ∈ ds, a ≠ b → a ≤ A)
    (hb : 7 * A ≤ b) : ∃ s : ℝ, 0 < s ∧ Lonely 8 ds s :=
  high_speed_tail (n := 8) (by norm_num) LRC.OrderSevenNative.existenceAtN_seven ds hpos hcard hbm
    hA0 hA (by norm_num; linarith)

end LRC.SpecN.HighSpeedInsertion
