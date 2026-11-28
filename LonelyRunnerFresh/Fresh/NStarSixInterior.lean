import Mathlib
import Fresh.NStarSixBase
import Fresh.NStarFiveFinal

/-!
# `NStarK 6`: the fast-interior analytic core (2026-11-29)

New file; nothing existing is edited.  Readings `1 ≤ a ≤ b ≤ c ≤ d`.

* `margin_win6` [L]: a `1/5`-clear instant `θ₀` of `{1, a, b}` (from `NStarK 5`) widens to a whole
  `1/6`-clear window `θ₀ ± 1/(30·b)`, inside reading 1's `1/6`-range (the `1/5 → 1/6` margin is
  exactly `1/30` in reading units, and each reading of `{1, a, b}` moves by at most `1/30`).
* `fast_interior_big6` [L]: `c ≥ 25·b` (with `d ≥ c`): reading `c` sweeps `25/15 = 5/3` over the
  margin window, so a whole `c`-good arc sits inside it (`contains_arc6`); `d ≥ c` sweeps `≥ 2/3 ≥
  1/3` over that arc, so `sweep_clear6` finds the final point.
  This bounds the fast-interior generated region to `c/b ∈ (5, 25)`: the margin-window FORM on
  `5·b < c < 25·b` is falsified (`experiments/n8/nstar6_margin_falsify_v1.out`, 414/4000 exact
  samples), so that strip needs 4-variable point pieces (hfi); `c ≥ 25·b` is this lemma.
-/

open Classical

namespace Fresh.NStarSixInterior

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix Fresh.NStarFiveFinal

/-- **Margin window.**  A `1/5`-clear instant of `{1, a, b}` widens to a `1/6`-clear window of
radius `1/(30·b)` inside reading 1's `1/6`-range. -/
theorem margin_win6 {a b θ₀ t : ℝ} (ha1 : 1 ≤ a) (hab' : a ≤ b)
    (hclr : ∀ s ∈ ({1, a, b} : Finset ℝ), (1 / 5 : ℝ) ≤ distInt (s * θ₀))
    (hrange : InRangeK 5 θ₀) (hwt : |t - θ₀| ≤ 1 / (30 * b)) :
    (1 / 6 : ℝ) ≤ distInt t ∧ (1 / 6 : ℝ) ≤ distInt (a * t) ∧ (1 / 6 : ℝ) ≤ distInt (b * t) ∧
      InRangeK 6 t := by
  have hb : 1 ≤ b := le_trans ha1 hab'
  have hb0 : 0 < b := lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hb
  have hrad : 1 / (30 * b) ≤ 1 / 30 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b) (by norm_num : (0 : ℝ) < 30)]
    linarith
  have hwt' : θ₀ - 1 / (30 * b) ≤ t ∧ t ≤ θ₀ + 1 / (30 * b) := by
    rcases abs_le.mp hwt with ⟨h1, h2⟩
    constructor <;> linarith
  have hmain : ∀ s ∈ ({1, a, b} : Finset ℝ), (1 / 6 : ℝ) ≤ distInt (s * t) := by
    intro s hs
    have hs1 := hclr s hs
    have hs2 := dI_le (s * θ₀) (s * t)
    have hsb : 0 < s ∧ s ≤ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨by norm_num, le_trans ha1 hab'⟩
      · exact ⟨by linarith, hab'⟩
      · exact ⟨by linarith, le_refl _⟩
    have hmove : |s * t - s * θ₀| ≤ 1 / 30 := by
      have hh : |s * t - s * θ₀| = s * |t - θ₀| := by
        rw [← mul_sub, abs_mul, abs_of_pos hsb.1]
      have h2 : s * |t - θ₀| ≤ s * (1 / (30 * b)) :=
        mul_le_mul_of_nonneg_left hwt hsb.1.le
      have h3 : s * (1 / (30 * b)) ≤ b * (1 / (30 * b)) :=
        mul_le_mul_of_nonneg_right hsb.2 (show (0 : ℝ) ≤ 1 / (30 * b) by positivity)
      have h4 : b * (1 / (30 * b)) = 1 / 30 := by field_simp
      rw [hh]
      exact le_trans (le_trans h2 h3) h4.le
    have habs : |s * θ₀ - s * t| = |s * t - s * θ₀| := abs_sub_comm _ _
    linarith
  refine ⟨by simpa using hmain 1 (by simp), hmain a (by simp), hmain b (by simp), ?_⟩
  rcases hrange with ⟨l1, l2⟩ | ⟨l1, l2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · linarith [hwt'.1, l1, hrad]
    · linarith [hwt'.2, l2, hrad]
  · refine Or.inr ⟨?_, ?_⟩
    · linarith [hwt'.1, l1, hrad]
    · linarith [hwt'.2, l2, hrad]

#print axioms margin_win6

/-- **Fast interior, large ratio.**  `c ≥ 25·b`, `d ≥ c`: the 5-set is `1/6`-clear. -/
theorem fast_interior_big6 {a b c d : ℝ} (h1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hc25 : 25 * b ≤ c) :
    ClearInRange 6 ({1, a, b, c, d} : Finset ℝ) := by
  have hb1 : (1 : ℝ) ≤ b := le_trans h1 hab
  have hb0 : 0 < b := lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hb1
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  obtain ⟨θ₀, hrange, hclr⟩ :=
    nStarK_five ({1, a, b} : Finset ℝ) (by simp)
      (fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> linarith)
      (le_trans Finset.card_le_three (by norm_num : (3 : ℕ) ≤ 5 - 1))
  set lo := θ₀ - 1 / (30 * b) with hlo
  set hi := θ₀ + 1 / (30 * b) with hhi
  have hlohi : lo ≤ hi := by
    have hp : (0 : ℝ) ≤ 1 / (30 * b) := by positivity
    rw [hlo, hhi]
    linarith
  have hw : ∀ t, lo ≤ t → t ≤ hi → (1 / 6 : ℝ) ≤ distInt t ∧ (1 / 6 : ℝ) ≤ distInt (a * t) ∧
      (1 / 6 : ℝ) ≤ distInt (b * t) ∧ InRangeK 6 t := fun t ht0 ht1 =>
    margin_win6 (by linarith) hab hclr hrange (by rw [abs_le]; constructor <;> linarith)
  have hcsw : 5 / 3 ≤ c * hi - c * lo := by
    have hdl : hi - lo = 2 / (30 * b) := by rw [hhi, hlo]; ring
    have hd2 : c * hi - c * lo = c * (hi - lo) := by ring
    rw [hd2, hdl]
    have he : c * (2 / (30 * b)) = 2 * c / (30 * b) := by ring
    rw [he, le_div_iff₀ (by positivity : (0 : ℝ) < 30 * b)]
    linarith
  obtain ⟨m, hm1, hm2⟩ := contains_arc6 (y₀ := c * lo) (y₁ := c * hi) hcsw
  set t₀ := ((m : ℝ) + 1 / 6) / c with ht₀
  set t₁ := ((m : ℝ) + 5 / 6) / c with ht₁
  have ht0lo : lo ≤ t₀ := by
    rw [ht₀, le_div_iff₀ hc0]; linarith [hm1]
  have ht1hi : t₁ ≤ hi := by
    rw [ht₁, div_le_iff₀ hc0]; linarith [hm2]
  have ht01 : t₀ ≤ t₁ := by
    rw [ht₀, ht₁, div_le_div_iff₀ hc0 hc0]; linarith
  have hct0 : c * t₀ = (m : ℝ) + 1 / 6 := by rw [ht₀]; field_simp
  have hct1 : c * t₁ = (m : ℝ) + 5 / 6 := by rw [ht₁]; field_simp
  have hlen : 1 / 3 ≤ d * (t₁ - t₀) := by
    have h2 : 2 / (3 * c) ≤ t₁ - t₀ := by
      have e : t₁ - t₀ = 2 / (3 * c) := by rw [ht₁, ht₀]; field_simp; ring
      rw [e]
    exact top_len hc0 hcd h2
  obtain ⟨t, ht0, ht1, htd⟩ := sweep_clear6 hd0 ht01 hlen
  have hwin := hw t (ht0lo.trans ht0) (ht1.trans ht1hi)
  refine ⟨t, hwin.2.2.2, ?_⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | hc_ | rfl
  · simpa using hwin.1
  · exact hwin.2.1
  · exact hwin.2.2.1
  · rw [hc_]
    have h3 : c * t₀ ≤ c * t := mul_le_mul_of_nonneg_left ht0 (le_of_lt hc0)
    have h4 : c * t ≤ c * t₁ := mul_le_mul_of_nonneg_left ht1 (le_of_lt hc0)
    exact dI_sixth_of_shift m (by linarith) (by linarith)
  · exact htd

#print axioms fast_interior_big6

end Fresh.NStarSixInterior
