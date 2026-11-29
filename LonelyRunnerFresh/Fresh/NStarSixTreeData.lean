import Mathlib
import Fresh.NStarSixBase
import Fresh.TailFastLadder

/-!
# `NStarK 6`: the tree-leaf payload (2026-11-29)

New file; nothing existing is edited.  The parametric payload that consumes one emitted window
piece from `experiments/n8/nstar6_tree_emit_v2.py` (the bisection-tree leaves over
`a ∈ [A, A+1], b/a ∈ [1, 5], c/b ∈ [1, 5]`, exact rationals).  A leaf is a box
`(a₀, a₁) × (s₀, s₁) × (t₀, t₁)` in `(a, b−a, c−b)` carrying a window piece: a rational interval
`[w₀, w₁]` (inside one of reading 1's `1/6`-ranges) on which readings `a, b, c` each hold a whole
good arc (shifts `m₁, m₂, m₃`).

* `win_leaf6_all` [L]: the cap-free leaf — window length ≥ `2/(3·c)` (the `top_len` threshold)
  serves EVERY top reading `d ≥ c`.
* `win_leaf6_cap` [L]: the capped leaf — window length ≥ `1/(3·K·c)` serves every `d ≥ K·c`
  (with `K` the emitted cap: `K = 2` for the `c/6`-windows, `K = 3` for the `c/9`-windows,
  `K = 5` for the `c/15`-windows).  The piece conditions are linear in `(a, b−a, c−b)`, so a
  generated leaf closes each by `linarith` from its box bounds (the endpoint form of
  `clear_win_bounds`).
-/

open Classical

namespace Fresh.NStarSixTreeData

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix

/-- **The leaf payload, cap-free form.**  Readings `1 ≤ a ≤ b ≤ c ≤ d` with `d` arbitrary above
`c`; a window `[w₀, w₁]` inside reading 1's `1/6`-range with `a, b, c` on whole good arcs over the
whole window and window length ≥ `2/(3·c)`: the 5-set is `1/6`-clear in range. -/
theorem win_leaf6_all {a b c d w₀ w₁ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hr1 : 1 / 6 ≤ w₀) (hr2 : w₁ ≤ 5 / 6)
    (ha1 : ∃ n : ℤ, (n : ℝ) + 1 / 6 ≤ a * w₀ ∧ a * w₁ ≤ (n : ℝ) + 5 / 6)
    (hb1 : ∃ m : ℤ, (m : ℝ) + 1 / 6 ≤ b * w₀ ∧ b * w₁ ≤ (m : ℝ) + 5 / 6)
    (hc1 : ∃ k : ℤ, (k : ℝ) + 1 / 6 ≤ c * w₀ ∧ c * w₁ ≤ (k : ℝ) + 5 / 6)
    (hlen : 2 / (3 * c) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hlen' : (2 : ℝ) ≤ (w₁ - w₀) * (3 * c) := by
    field_simp at hlen ⊢
    linarith [hlen, hc0]
  have hw01 : w₀ ≤ w₁ := by
    by_contra hq
    push_neg at hq
    have hneg : (w₁ - w₀) * (3 * c) < 0 := by
      nlinarith [hq, hc0]
    linarith [hlen', hneg]
  refine top_sweep6 hd0 hw01 (top_len hc0 hcd hlen) ?_ ?_
  · refine clear_win_bounds hw01 ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> linarith
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h <;> subst h
      · exact ⟨0, by simpa using hr1, by simpa using hr2⟩
      · exact ha1
      · exact hb1
      · exact hc1
  · intro t ht0 ht1
    exact Or.inl ⟨by linarith, by linarith⟩

#print axioms win_leaf6_all

/-- **The leaf payload, capped form.**  Window length ≥ `1/(3·K·c)` serves every top reading
`d ≥ K·c` (`K` the emitted cap: 2 for `c/6`-windows, 3 for `c/9`-windows, 5 for `c/15`-windows). -/
theorem win_leaf6_cap {a b c d K w₀ w₁ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hK0 : 0 < K) (hlo : K * c ≤ d)
    (hr1 : 1 / 6 ≤ w₀) (hr2 : w₁ ≤ 5 / 6)
    (ha1 : ∃ n : ℤ, (n : ℝ) + 1 / 6 ≤ a * w₀ ∧ a * w₁ ≤ (n : ℝ) + 5 / 6)
    (hb1 : ∃ m : ℤ, (m : ℝ) + 1 / 6 ≤ b * w₀ ∧ b * w₁ ≤ (m : ℝ) + 5 / 6)
    (hc1 : ∃ k : ℤ, (k : ℝ) + 1 / 6 ≤ c * w₀ ∧ c * w₁ ≤ (k : ℝ) + 5 / 6)
    (hlen : 1 / (3 * K * c) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hKcp : (0 : ℝ) < K * c := mul_pos hK0 hc0
  have hd0 : 0 < d := by linarith [hKcp, hlo]
  have hlen' : (1 : ℝ) ≤ (w₁ - w₀) * (3 * K * c) := by
    have hc0 : (0 : ℝ) < c := by linarith
    field_simp at hlen ⊢
    linarith [hlen, hc0, hK0]
  have hw01 : w₀ ≤ w₁ := by
    by_contra hq
    push_neg at hq
    have hneg : (w₁ - w₀) * (3 * K * c) < 0 := by
      nlinarith [hq, hKcp]
    linarith [hlen', hneg]
  have hlen' : 1 / 3 ≤ d * (w₁ - w₀) := by
    have h2 : (0 : ℝ) ≤ d := by linarith
    have h3 : d * (w₁ - w₀) ≥ d * (1 / (3 * K * c)) :=
      mul_le_mul_of_nonneg_left hlen h2
    have h4 : K * c * (1 / (3 * K * c)) ≤ d * (1 / (3 * K * c)) :=
      mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 1 / (3 * K * c))
    have h5 : K * c * (1 / (3 * K * c)) = 1 / 3 := by
      field_simp
    linarith [h3, h4, h5]
  refine top_sweep6 hd0 hw01 hlen' ?_ ?_
  · refine clear_win_bounds hw01 ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> linarith
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h <;> subst h
      · exact ⟨0, by simpa using hr1, by simpa using hr2⟩
      · exact ha1
      · exact hb1
      · exact hc1
  · intro t ht0 ht1
    exact Or.inl ⟨by linarith, by linarith⟩

#print axioms win_leaf6_cap

end Fresh.NStarSixTreeData
