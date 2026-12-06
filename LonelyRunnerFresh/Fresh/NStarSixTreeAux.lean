import Mathlib
import Fresh.NStarSixTreeData

/-!
# `NStarK 6`: the tree-leaf consumption layer (2026-12-06)

New file; nothing existing is edited.  Three pieces over the landed payload
`Fresh.NStarSixTreeData` (`win_leaf6_all` / `win_leaf6_cap`, the W0 form: window inside
reading 1's first good arc `[1/6, 5/6]`):

* `win_leaf6_cap_n1` [L]: the W1 form -- window inside reading 1's SECOND good arc
  `[7/6, 11/6]` (the emitted `range = 1` leaves); the payload proof repeated with the
  reading-1 arc at `n = 1` and `InRangeK` via `Or.inr`.
* `leaf_cap1_r0`, `leaf_cap1_r1`, `leaf_cap1` [L]: the ONE-CALL leaf theorems the emitted
  chunks use.  Given the leaf's box bounds `(a₀..a₁) × (s₀..s₁) × (t₀..t₁)` in
  `(a, b-a, c-b)` (as explicit arguments, literals at every call site), the window
  `w₀, w₁`, the shifts `ma, mb, mc`, and the range flag `rn ∈ {0, 1}`, they derive
  `win_leaf6_cap` (K = 1) / `win_leaf6_cap_n1` from the bound facts.  The arc conditions are
  stated at the BOX BOUNDS (constants), so every leaf call closes them by `norm_num` /
  `linarith` -- no per-leaf payload re-proofs.
* `inBox6` [D]: the residue-box membership predicate for the emitted open-region lists.
-/

open Classical

namespace Fresh.NStarSixTreeAux

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix Fresh.NStarSixTreeData

/-- **The W1 payload**: window inside reading 1's second good arc `[7/6, 11/6]`, `K·c ≤ d`. -/
theorem win_leaf6_cap_n1 {a b c d K w₀ w₁ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hK0 : 0 < K) (hlo : K * c ≤ d)
    (hr1 : 7 / 6 ≤ w₀) (hr2 : w₁ ≤ 11 / 6)
    (ha1 : ∃ n : ℤ, (n : ℝ) + 1 / 6 ≤ a * w₀ ∧ a * w₁ ≤ (n : ℝ) + 5 / 6)
    (hb1 : ∃ m : ℤ, (m : ℝ) + 1 / 6 ≤ b * w₀ ∧ b * w₁ ≤ (m : ℝ) + 5 / 6)
    (hc1 : ∃ k : ℤ, (k : ℝ) + 1 / 6 ≤ c * w₀ ∧ c * w₁ ≤ (k : ℝ) + 5 / 6)
    (hlen : 1 / (3 * K * c) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hc0 : 0 < c := by linarith
  have hKcp : (0 : ℝ) < K * c := mul_pos hK0 hc0
  have hd0 : 0 < d := by linarith [hKcp, hlo]
  have hlen' : (1 : ℝ) ≤ (w₁ - w₀) * (3 * K * c) := by
    field_simp at hlen ⊢
    linarith [hlen, hc0, hK0]
  have hw01 : w₀ ≤ w₁ := by
    by_contra hq
    push_neg at hq
    have hneg : (w₁ - w₀) * (3 * K * c) < 0 := by
      nlinarith [hq, hKcp]
    linarith [hlen', hneg]
  have hlen'' : 1 / 3 ≤ d * (w₁ - w₀) := by
    have h2 : (0 : ℝ) ≤ d := by linarith
    have h3 : d * (w₁ - w₀) ≥ d * (1 / (3 * K * c)) :=
      mul_le_mul_of_nonneg_left hlen h2
    have h4 : K * c * (1 / (3 * K * c)) ≤ d * (1 / (3 * K * c)) :=
      mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 1 / (3 * K * c))
    have h5 : K * c * (1 / (3 * K * c)) = 1 / 3 := by
      field_simp
    linarith [h3, h4, h5]
  refine top_sweep6 hd0 hw01 hlen'' ?_ ?_
  · refine clear_win_bounds hw01 ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> linarith
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h <;> subst h
      · exact ⟨1, by linarith, by linarith⟩
      · exact ha1
      · exact hb1
      · exact hc1
  · intro t ht0 ht1
    exact Or.inr ⟨by linarith, by linarith⟩

#print axioms win_leaf6_cap_n1

/-- **The one-call W0 leaf** (`range = 0`): box bounds as explicit arguments; the arc
conditions at the bounds; K = 1. -/
theorem leaf_cap1_r0 {a b c d w₀ w₁ : ℝ} (h1 : 1 ≤ a) (hcd : c ≤ d)
    (ha0 a1 s0 s1 t0 t1 : ℝ) (ha0p : 1 ≤ a0) (hs0p : 0 ≤ s0) (ht0p : 0 ≤ t0)
    (hb : a0 ≤ a ∧ a ≤ a1 ∧ s0 ≤ b - a ∧ b - a ≤ s1 ∧ t0 ≤ c - b ∧ c - b ≤ t1)
    (ma mb mc : ℤ)
    (hma : (ma : ℝ) + 1 / 6 ≤ a0 * w₀ ∧ a1 * w₁ ≤ (ma : ℝ) + 5 / 6)
    (hmb : (mb : ℝ) + 1 / 6 ≤ (a0 + s0) * w₀ ∧ (a1 + s1) * w₁ ≤ (mb : ℝ) + 5 / 6)
    (hmc : (mc : ℝ) + 1 / 6 ≤ (a0 + s0 + t0) * w₀ ∧ (a1 + s1 + t1) * w₁ ≤ (mc : ℝ) + 5 / 6)
    (hr1 : 1 / 6 ≤ w₀) (hr2 : w₁ ≤ 5 / 6)
    (hwl : 1 / (3 * (a0 + s0 + t0)) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  obtain ⟨ha0b, ha1b, hs0b, hs1b, ht0b, ht1b⟩ := hb
  obtain ⟨hma1, hma2⟩ := hma
  obtain ⟨hmb1, hmb2⟩ := hmb
  obtain ⟨hmc1, hmc2⟩ := hmc
  have hap : 0 < a := by linarith
  have hw0p : (0 : ℝ) ≤ w₀ := le_trans (by norm_num) hr1
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hcp : 0 < c := by linarith
  have hlo : (1 : ℝ) * c ≤ d := by linarith
  have hc0b : a0 + s0 + t0 ≤ c := by linarith
  have hd1 : (0 : ℝ) < a0 + s0 + t0 := by linarith [ha0p, hs0p, ht0p]
  have h2 : (1 : ℝ) ≤ (w₁ - w₀) * (3 * (a0 + s0 + t0)) := by
    field_simp at hwl ⊢
    linarith [hwl]
  have hw1p : (0 : ℝ) ≤ w₁ := by
    have h3 : (0 : ℝ) < w₁ - w₀ := by
      by_contra hq
      push_neg at hq
      have hp : (w₁ - w₀) * (3 * (a0 + s0 + t0)) ≤ 0 := by nlinarith [hq, hd1]
      linarith [h2, hp]
    linarith
  refine win_leaf6_cap (K := (1 : ℝ)) hap hab hbc (by norm_num) hlo hr1 hr2
    ⟨ma, le_trans hma1 (mul_le_mul_of_nonneg_right ha0b hw0p),
      le_trans (mul_le_mul_of_nonneg_right ha1b hw1p) hma2⟩
    ⟨mb, le_trans hmb1 (mul_le_mul_of_nonneg_right (show a0 + s0 ≤ b by linarith) hw0p),
      le_trans (mul_le_mul_of_nonneg_right (show b ≤ a1 + s1 by linarith) hw1p) hmb2⟩
    ⟨mc, le_trans hmc1 (mul_le_mul_of_nonneg_right hc0b hw0p),
      le_trans (mul_le_mul_of_nonneg_right (show c ≤ a1 + s1 + t1 by linarith) hw1p) hmc2⟩ ?_
  have hkey : 1 / (3 * (1 : ℝ) * c) ≤ 1 / (3 * (a0 + s0 + t0)) := by
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3 * (a0 + s0 + t0))
      (by linarith : 3 * (a0 + s0 + t0) ≤ 3 * (1 : ℝ) * c)
  exact hkey.trans hwl

#print axioms leaf_cap1_r0

/-- **The one-call W1 leaf** (`range = 1`). -/
theorem leaf_cap1_r1 {a b c d w₀ w₁ : ℝ} (h1 : 1 ≤ a) (hcd : c ≤ d)
    (ha0 a1 s0 s1 t0 t1 : ℝ) (ha0p : 1 ≤ a0) (hs0p : 0 ≤ s0) (ht0p : 0 ≤ t0)
    (hb : a0 ≤ a ∧ a ≤ a1 ∧ s0 ≤ b - a ∧ b - a ≤ s1 ∧ t0 ≤ c - b ∧ c - b ≤ t1)
    (ma mb mc : ℤ)
    (hma : (ma : ℝ) + 1 / 6 ≤ a0 * w₀ ∧ a1 * w₁ ≤ (ma : ℝ) + 5 / 6)
    (hmb : (mb : ℝ) + 1 / 6 ≤ (a0 + s0) * w₀ ∧ (a1 + s1) * w₁ ≤ (mb : ℝ) + 5 / 6)
    (hmc : (mc : ℝ) + 1 / 6 ≤ (a0 + s0 + t0) * w₀ ∧ (a1 + s1 + t1) * w₁ ≤ (mc : ℝ) + 5 / 6)
    (hr1 : 7 / 6 ≤ w₀) (hr2 : w₁ ≤ 11 / 6)
    (hwl : 1 / (3 * (a0 + s0 + t0)) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  obtain ⟨ha0b, ha1b, hs0b, hs1b, ht0b, ht1b⟩ := hb
  obtain ⟨hma1, hma2⟩ := hma
  obtain ⟨hmb1, hmb2⟩ := hmb
  obtain ⟨hmc1, hmc2⟩ := hmc
  have hap : 0 < a := by linarith
  have hw0p : (0 : ℝ) ≤ w₀ := le_trans (by norm_num) hr1
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hcp : 0 < c := by linarith
  have hlo : (1 : ℝ) * c ≤ d := by linarith
  have hc0b : a0 + s0 + t0 ≤ c := by linarith
  have hd1 : (0 : ℝ) < a0 + s0 + t0 := by linarith [ha0p, hs0p, ht0p]
  have h2 : (1 : ℝ) ≤ (w₁ - w₀) * (3 * (a0 + s0 + t0)) := by
    field_simp at hwl ⊢
    linarith [hwl]
  have hw1p : (0 : ℝ) ≤ w₁ := by
    have h3 : (0 : ℝ) < w₁ - w₀ := by
      by_contra hq
      push_neg at hq
      have hp : (w₁ - w₀) * (3 * (a0 + s0 + t0)) ≤ 0 := by nlinarith [hq, hd1]
      linarith [h2, hp]
    linarith
  refine win_leaf6_cap_n1 hap hab hbc (by norm_num) hlo hr1 hr2
    ⟨ma, le_trans hma1 (mul_le_mul_of_nonneg_right ha0b hw0p),
      le_trans (mul_le_mul_of_nonneg_right ha1b hw1p) hma2⟩
    ⟨mb, le_trans hmb1 (mul_le_mul_of_nonneg_right (show a0 + s0 ≤ b by linarith) hw0p),
      le_trans (mul_le_mul_of_nonneg_right (show b ≤ a1 + s1 by linarith) hw1p) hmb2⟩
    ⟨mc, le_trans hmc1 (mul_le_mul_of_nonneg_right hc0b hw0p),
      le_trans (mul_le_mul_of_nonneg_right (show c ≤ a1 + s1 + t1 by linarith) hw1p) hmc2⟩ ?_
  have hkey : 1 / (3 * (1 : ℝ) * c) ≤ 1 / (3 * (a0 + s0 + t0)) := by
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3 * (a0 + s0 + t0))
      (by linarith : 3 * (a0 + s0 + t0) ≤ 3 * (1 : ℝ) * c)
  exact hkey.trans hwl

#print axioms leaf_cap1_r1

/-- **The one-call leaf for either range** (`rn = 0` or `rn = 1`). -/
theorem leaf_cap1 {a b c d w₀ w₁ : ℝ} (h1 : 1 ≤ a) (hcd : c ≤ d)
    (ha0 a1 s0 s1 t0 t1 : ℝ) (ha0p : 1 ≤ a0) (hs0p : 0 ≤ s0) (ht0p : 0 ≤ t0)
    (hb : a0 ≤ a ∧ a ≤ a1 ∧ s0 ≤ b - a ∧ b - a ≤ s1 ∧ t0 ≤ c - b ∧ c - b ≤ t1)
    (rn : ℤ) (hrn : rn = 0 ∨ rn = 1)
    (hr1 : (rn : ℝ) + 1 / 6 ≤ w₀) (hr2 : w₁ ≤ (rn : ℝ) + 5 / 6)
    (ma mb mc : ℤ)
    (hma : (ma : ℝ) + 1 / 6 ≤ a0 * w₀ ∧ a1 * w₁ ≤ (ma : ℝ) + 5 / 6)
    (hmb : (mb : ℝ) + 1 / 6 ≤ (a0 + s0) * w₀ ∧ (a1 + s1) * w₁ ≤ (mb : ℝ) + 5 / 6)
    (hmc : (mc : ℝ) + 1 / 6 ≤ (a0 + s0 + t0) * w₀ ∧ (a1 + s1 + t1) * w₁ ≤ (mc : ℝ) + 5 / 6)
    (hwl : 1 / (3 * (a0 + s0 + t0)) ≤ w₁ - w₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  rcases hrn with h0 | h1'
  · subst h0
    simp only [Int.cast_zero, zero_add] at hr1 hr2
    have hr1' : (1 : ℝ) / 6 ≤ w₀ := by linarith
    have hr2' : w₁ ≤ (5 : ℝ) / 6 := by linarith
    exact leaf_cap1_r0 h1 hcd ha0 a1 s0 s1 t0 t1 ha0p hs0p ht0p hb ma mb mc hma hmb hmc hr1' hr2' hwl
  · subst h1'
    simp only [Int.cast_one] at hr1 hr2
    have hr1' : (7 : ℝ) / 6 ≤ w₀ := by linarith
    have hr2' : w₁ ≤ (11 : ℝ) / 6 := by linarith
    exact leaf_cap1_r1 h1 hcd ha0 a1 s0 s1 t0 t1 ha0p hs0p ht0p hb ma mb mc hma hmb hmc hr1' hr2' hwl

#print axioms leaf_cap1

/-- The residue-box membership predicate (the emitted open-region lists). -/
def InBox6 (x s t : ℝ) (a0 a1 s0 s1 t0 t1 : ℝ) : Prop :=
  a0 ≤ x ∧ x ≤ a1 ∧ s0 ≤ s ∧ s ≤ s1 ∧ t0 ≤ t ∧ t ≤ t1

end Fresh.NStarSixTreeAux
