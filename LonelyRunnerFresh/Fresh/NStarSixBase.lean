import Mathlib
import Fresh.TailFastLadder
import Fresh.TailFastLadderBase

/-!
# Level-6 base: windows, sweeps, and the top reading (2026-11-29)

New file; nothing existing is edited.  The level-6 statements (`k = 6`): a reading is `1/6`-clear
when its position lies in a good arc `[m + 1/6, m + 5/6]` (length `2/3`, blocked arc `1/3`), and
reading 1's range is `InRangeK 6`, i.e. `[1/6, 5/6] ∪ [7/6, 11/6]`.

**The shape of the level-6 proof.**  The top reading is handled by a window, not a point: if every
reading of `S` is `1/6`-clear at every point of an interval `[t₀, t₁]` inside reading 1's range and
`d` sweeps at least its blocked arc `1/3` over `[t₀, t₁]`, then some `t ∈ [t₀, t₁]` is `1/6`-clear
for `d` as well (`top_sweep6`), so `ClearInRange 6 (insert d S)` holds.  A window of length
`2/(3c)` serves every top reading `d ≥ c` (`top_len`), so the `d/c ∈ [1, 5]` direction of
`NStarK 6` collapses into the window length target.

* `dI_sixth_of_shift` [L]: one `1/6`-clear condition, multiplied form.
* `contains_arc6` [L]: a closed interval of length `5/3` contains a whole good arc (the constant is
  sharp: `(m + 1/6 + ε, m + 7/3 − ε)` contains no good arc).
* `sweep_clear6` [L]: a sweep of at least the blocked arc meets a clear point.
* `clear_win_bounds`, `top_sweep6`, `top_len` [L]: the window form of the top reading.
-/

open Classical

namespace Fresh.TailFastLadderSix

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderBase

/-- A point at distance `[1/6, 5/6]` past an integer is `1/6`-clear. -/
theorem dI_sixth_of_shift {y : ℝ} (m : ℤ) (h1 : 1 / 6 ≤ y - m) (h2 : y - m ≤ 5 / 6) :
    1 / 6 ≤ distInt y := by
  have e : y = (y - m) + (m : ℤ) := by ring
  rw [e, Fresh.Cascade.distInt_add_int]
  exact dI_ge_of_mem (by norm_num) (by norm_num) h1 (by linarith)

#print axioms dI_sixth_of_shift

/-- **Arc containment.**  A closed interval of length at least `5/3` contains a whole good arc
`[m + 1/6, m + 5/6]`. -/
theorem contains_arc6 {y₀ y₁ : ℝ} (h : 5 / 3 ≤ y₁ - y₀) :
    ∃ m : ℤ, y₀ ≤ (m : ℝ) + 1 / 6 ∧ (m : ℝ) + 5 / 6 ≤ y₁ := by
  refine ⟨⌈y₀ - 1 / 6⌉, ?_, ?_⟩
  · linarith [Int.le_ceil (y₀ - 1 / 6)]
  · have h2 := Int.ceil_lt_add_one (y₀ - 1 / 6)
    linarith

#print axioms contains_arc6

/-- **Sweep.**  A reading sweeping at least its blocked arc `1/3` over `[t₀, t₁]` is `1/6`-clear
somewhere in it. -/
theorem sweep_clear6 {s t₀ t₁ : ℝ} (hs : 0 < s) (ht : t₀ ≤ t₁) (hsw : 1 / 3 ≤ s * (t₁ - t₀)) :
    ∃ t, t₀ ≤ t ∧ t ≤ t₁ ∧ 1 / 6 ≤ distInt (s * t) := by
  set K := ⌈s * t₀ - 1 / 6⌉ with hK
  have h1 : s * t₀ - 1 / 6 ≤ (K : ℝ) := Int.le_ceil _
  have h2 : (K : ℝ) < s * t₀ - 1 / 6 + 1 := Int.ceil_lt_add_one _
  by_cases hc : (K : ℝ) + 1 / 6 ≤ s * t₁
  · refine ⟨((K : ℝ) + 1 / 6) / s, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_le_iff₀ hs]; linarith
    · rw [mul_div_cancel₀ _ hs.ne']
      exact dI_sixth_of_shift K (by ring_nf; norm_num) (by ring_nf; norm_num)
  · push_neg at hc
    refine ⟨t₀, le_rfl, ht, dI_sixth_of_shift (K - 1) ?_ ?_⟩
    · push_cast; linarith
    · push_cast; linarith

#print axioms sweep_clear6

/-- The pointwise form of a window proof: one good arc per reading, read off at the endpoints. -/
theorem clear_win_bounds {S : Finset ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hpos : ∀ s ∈ S, 0 < s)
    (h : ∀ s ∈ S, ∃ m : ℤ, (m : ℝ) + 1 / 6 ≤ s * t₀ ∧ s * t₁ ≤ (m : ℝ) + 5 / 6) :
    ∀ s ∈ S, ∀ t, t₀ ≤ t → t ≤ t₁ → 1 / 6 ≤ distInt (s * t) := by
  intro s hs t ht0 ht1
  obtain ⟨m, hm1, hm2⟩ := h s hs
  have hs0 : 0 < s := hpos s hs
  have hlo : s * t₀ ≤ s * t := mul_le_mul_of_nonneg_left ht0 (le_of_lt hs0)
  have hhi : s * t ≤ s * t₁ := mul_le_mul_of_nonneg_left ht1 (le_of_lt hs0)
  exact dI_sixth_of_shift m (by linarith) (by linarith)

#print axioms clear_win_bounds

/-- **The top reading by window.**  If `S` is `1/6`-clear on a window inside reading 1's `1/6`-range
and `d` sweeps at least its blocked arc `1/3` over the window, the window holds a point that is
`1/6`-clear for all of `insert d S`. -/
theorem top_sweep6 {S : Finset ℝ} {d t₀ t₁ : ℝ} (hd : 0 < d) (ht : t₀ ≤ t₁)
    (hlen : 1 / 3 ≤ d * (t₁ - t₀))
    (hclr : ∀ s ∈ S, ∀ t, t₀ ≤ t → t ≤ t₁ → 1 / 6 ≤ distInt (s * t))
    (hwin : ∀ t, t₀ ≤ t → t ≤ t₁ → InRangeK 6 t) :
    ClearInRange 6 (insert d S) := by
  obtain ⟨t, ht0, ht1, htc⟩ := sweep_clear6 hd ht hlen
  refine ⟨t, hwin _ ht0 ht1, ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · exact htc
  · exact hclr s hs' _ ht0 ht1

#print axioms top_sweep6

/-- The window length `2/(3c)` serves every top reading `d ≥ c`. -/
theorem top_len {c d t₀ t₁ : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hlen : 2 / (3 * c) ≤ t₁ - t₀) :
    1 / 3 ≤ d * (t₁ - t₀) := by
  have h1 : d * (2 / (3 * c)) ≤ d * (t₁ - t₀) :=
    mul_le_mul_of_nonneg_left hlen (by linarith : 0 ≤ d)
  have h2 : (1 / 3 : ℝ) ≤ d * (2 / (3 * c)) := by
    have e : d * (2 / (3 * c)) = 2 * d / (3 * c) := by ring
    rw [e, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * c)]
    linarith
  linarith

#print axioms top_len

end Fresh.TailFastLadderSix
