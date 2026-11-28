import Mathlib
import Fresh.NStarSixBase

/-!
# `NStarK 6`: the wide-ratio analytic family (2026-11-29)

New file; nothing existing is edited.  Readings `1 ≤ a ≤ b ≤ c ≤ d`.  If the ratios are wide —
`b ≥ (5/2)·a` and `c ≥ (5/2)·b` — and `a ≥ 5/2` (arc `n = ⌈(a − 1)/6⌉` of reading `a` lies inside
`W₀ = [1/6, 5/6]`), then full good arcs nest: reading `b` sweeps `(2/3)·(b/a) ≥ 5/3` over the
`a`-arc, so a whole `b`-good arc sits inside it (`contains_arc6`); reading `c` sweeps `(2/3)·(c/b)`
over that, so a whole `c`-good arc sits inside the `b`-good arc.  That `c`-arc is the window:
`{1, a, b, c}` are `1/6`-clear on it, its length is `2/(3c)`, and `top_sweep6` reads the top
reading `d ≥ c` off it.

* `wide_ratio6` [L]: `a ≥ 5/2`, `(5/2)·a ≤ b ≤ c`, `(5/2)·b ≤ c ≤ d` imply `ClearInRange 6`.
-/

open Classical

namespace Fresh.NStarSixWide

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix

theorem wide_ratio6 {a b c d : ℝ} (ha : 5 / 2 ≤ a) (hab : a ≤ b) (hb5 : 5 / 2 * a ≤ b)
    (hbc : b ≤ c) (hc5 : 5 / 2 * b ≤ c) (hcd : c ≤ d) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  -- arc of reading a: n = ceil((a-1)/6)
  set n := ⌈(a - 1) / 6⌉ with hn
  have hn1 : (a - 1) / 6 ≤ (n : ℝ) := Int.le_ceil _
  have hn2 : (n : ℝ) < (a + 5) / 6 := by
    have : (a + 5) / 6 = (a - 1) / 6 + 1 := by ring
    rw [this]
    exact Int.ceil_lt_add_one _
  have h55 : (a + 5) / 6 ≤ 5 * (a - 1) / 6 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have hn5 : (n : ℝ) < 5 * (a - 1) / 6 := lt_of_lt_of_le hn2 h55
  set θ₀ := ((n : ℝ) + 1 / 6) / a with hθ₀
  set θ₁ := ((n : ℝ) + 5 / 6) / a with hθ₁
  have hθ0 : 1 / 6 ≤ θ₀ := by
    rw [hθ₀, le_div_iff₀ ha0]; linarith
  have hθ1 : θ₁ ≤ 5 / 6 := by
    have e : 5 * (a - 1) / 6 + 5 / 6 = 5 * a / 6 := by ring
    have hlt : (n : ℝ) + 5 / 6 < 5 * a / 6 := by rw [← e]; linarith
    rw [hθ₁, div_le_iff₀ ha0]
    linarith
  have haθ0 : a * θ₀ = (n : ℝ) + 1 / 6 := by rw [hθ₀]; field_simp
  have haθ1 : a * θ₁ = (n : ℝ) + 5 / 6 := by rw [hθ₁]; field_simp
  -- a whole b-good arc inside the a-arc
  have hdθ : θ₁ - θ₀ = 2 / (3 * a) := by
    rw [hθ₁, hθ₀]; field_simp; ring
  have hswb : 5 / 3 ≤ b * θ₁ - b * θ₀ := by
    have hd : b * θ₁ - b * θ₀ = b * (θ₁ - θ₀) := by ring
    rw [hd, hdθ]
    have e : b * (2 / (3 * a)) = 2 * b / (3 * a) := by ring
    rw [e, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * a)]
    linarith
  obtain ⟨m, hm1, hm2⟩ := contains_arc6 (y₀ := b * θ₀) (y₁ := b * θ₁) hswb
  set u₀ := ((m : ℝ) + 1 / 6) / b with hu₀
  set u₁ := ((m : ℝ) + 5 / 6) / b with hu₁
  have hu0θ : θ₀ ≤ u₀ := by
    rw [hu₀, le_div_iff₀ hb0]; linarith [hm1]
  have hu1θ : u₁ ≤ θ₁ := by
    rw [hu₁, div_le_iff₀ hb0]; linarith [hm2]
  have hbu0 : b * u₀ = (m : ℝ) + 1 / 6 := by rw [hu₀]; field_simp
  have hbu1 : b * u₁ = (m : ℝ) + 5 / 6 := by rw [hu₁]; field_simp
  -- a whole c-good arc inside the b-good arc
  have hdu : u₁ - u₀ = 2 / (3 * b) := by
    rw [hu₁, hu₀]; field_simp; ring
  have hswc : 5 / 3 ≤ c * u₁ - c * u₀ := by
    have hd : c * u₁ - c * u₀ = c * (u₁ - u₀) := by ring
    rw [hd, hdu]
    have e : c * (2 / (3 * b)) = 2 * c / (3 * b) := by ring
    rw [e, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * b)]
    linarith
  obtain ⟨k, hk1, hk2⟩ := contains_arc6 (y₀ := c * u₀) (y₁ := c * u₁) hswc
  set t₀ := ((k : ℝ) + 1 / 6) / c with ht₀
  set t₁ := ((k : ℝ) + 5 / 6) / c with ht₁
  have ht0le : t₀ ≤ t₁ := by
    rw [ht₀, ht₁, div_le_div_iff₀ hc0 hc0]; linarith
  have hu0le : u₀ ≤ u₁ := by
    rw [hu₀, hu₁, div_le_div_iff₀ hb0 hb0]; linarith
  have ht0u : u₀ ≤ t₀ := by
    rw [ht₀, le_div_iff₀ hc0]; linarith [hk1]
  have ht1u : t₁ ≤ u₁ := by
    rw [ht₁, div_le_iff₀ hc0]; linarith [hk2]
  have hct0 : c * t₀ = (k : ℝ) + 1 / 6 := by rw [ht₀]; field_simp
  have hct1 : c * t₁ = (k : ℝ) + 5 / 6 := by rw [ht₁]; field_simp
  -- the window bounds
  have h1lo : (0 : ℝ) + 1 / 6 ≤ t₀ := by linarith [hθ0, hu0θ, ht0u]
  have h1hi : t₁ ≤ (0 : ℝ) + 5 / 6 := by linarith [hθ1, hu1θ, ht1u]
  have alo : (n : ℝ) + 1 / 6 ≤ a * t₀ := by
    rw [← haθ0]; exact mul_le_mul_of_nonneg_left (hu0θ.trans ht0u) ha0.le
  have ahi : a * t₁ ≤ (n : ℝ) + 5 / 6 := by
    rw [← haθ1]; exact mul_le_mul_of_nonneg_left (ht1u.trans hu1θ) ha0.le
  have blo : (m : ℝ) + 1 / 6 ≤ b * t₀ := by
    rw [← hbu0]; exact mul_le_mul_of_nonneg_left ht0u hb0.le
  have bhi : b * t₁ ≤ (m : ℝ) + 5 / 6 := by
    rw [← hbu1]; exact mul_le_mul_of_nonneg_left ht1u hb0.le
  have hlen : 2 / (3 * c) ≤ t₁ - t₀ := by
    have e : t₁ - t₀ = 2 / (3 * c) := by
      rw [ht₁, ht₀]; field_simp; ring
    rw [e]
  refine top_sweep6 hd0 ht0le (top_len hc0 hcd hlen) ?_ ?_
  · refine clear_win_bounds ht0le ?_ ?_
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> linarith
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h | h | h | h <;> subst h
      · exact ⟨0, by simpa using h1lo, by simpa using h1hi⟩
      · exact ⟨n, alo, ahi⟩
      · exact ⟨m, blo, bhi⟩
      · exact ⟨k, by rw [hct0], by rw [hct1]⟩
  · intro t ht0 ht1
    exact Or.inl ⟨by linarith [h1lo, ht0], by linarith [h1hi, ht1]⟩

#print axioms wide_ratio6

end Fresh.NStarSixWide
