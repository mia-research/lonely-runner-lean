import Mathlib
import Fresh.NStarSixBase

/-!
# `NStarK 6`: the rotation family (2026-11-29)

New file; nothing existing is edited.  Readings `1 ≤ a ≤ b ≤ c ≤ d`, `α = (b − a)/a`.

**Mechanism** (frame step, rule 1, displacement).  Arc `n` of reading `a` lies inside `W₀` when
`(a−1)/6 ≤ n ≤ 5(a−1)/6`; then reading 1 and reading `a` are `1/6`-clear on the whole arc
`[θ₀, θ₁] = [(6n+1)/(6a), (6n+5)/(6a)]`.  Reading `b`'s position runs from `L = b·θ₀` to
`L + 2b/(3a)`; the phase window `L ∈ [m − α/3, m + 1/2]` makes the b-clear stretch
`[max L (m+1/6), min (m+5/6) (L + 2b/(3a))]` have `b`-length ≥ 1/3 — all four max/min cases:
`2/3`, `≥ 1/2 + α/3`, `≥ 1/3`, `= 2b/(3a) ≥ 2/3`.  `stretch4` turns such a stretch into the full
5-set statement (`c ≥ 5·b` sweeps `≥ 5/3` over it: a whole `c`-good arc inside by `contains_arc6`;
`top_sweep6` reads `d ≥ c`).

**The phases.**  `g(n) = L(n) − n` satisfies `b(6n+1) = 6a(n + g(n))` and advances by `α` per arc.
* `arc_phase6`: the window `g(n) ∈ [k − α/3, k + 1/2]` (k integer) gives `arc_stretch6` at
  `(n, n+k)` — two linear rearrangements.
* `rotation_low6`: `a ≥ 5/2`, `(b−a)(a+6) ≤ 2a`: the phase `g(n₀) = 1/6 + (b−a)(6n₀+1)/(6a)`
  (n₀ = ⌈(a−1)/6⌉, so `6n₀+1 ≤ a+6`) is already in the window at `k = 0`.
* `rotation_high6` (forward regime): `a ≥ 5/2`, `b > a`, `4(b−a) ≤ 3a` (α ≤ 3/4), budget
  `(4a−20)(b−a) ≥ 3a` (i.e. `3 ≤ 4α(a−5)`), `c ≥ 5·b`.  With `K = ⌊g(n₀)⌋`, `f₀ = g(n₀) − K ∈
  [0,1)`: if `f₀ ≤ 1/2` the window is at `(n₀, K)`; if `f₀ ≥ 1 − α/3` at `(n₀, K+1)`; else
  `X = 1 − α/3 − f₀ ∈ (0, 1/2 − α/3]` and `j = ⌈X/α⌉` steps land the phase in
  `[−α/3, 3/2 − α/3) ⊆ [−α/3, 1/2]` at lap `K+1` (the overshoot is `f₀ + jα < 1 − α/3 + α ≤ 3/2`),
  with `n₀ + j ≤ n₁ = ⌊5(a−1)/6⌋` from the budget — exactly tight:
  `(1/2 − α/3)/α + 1 ≤ (2a−8)/3 ⟺ 3 ≤ 4α(a−5)`, and `n₁ − n₀ ≥ (2a−8)/3`.
  NOT landed (recorded): the backward regime `3/4 < α < 1` — the walk wraps and can stay in the
  complement (arc length `1/2 − α/3`) for at most `(1/2 − α/3)/(1 − α)` consecutive wrapped steps,
  giving the budget `α ≤ (B − 1/2)/(B − 1/3)`; the wrap-count argument is not formalized here, so
  that region remains in the generated-cover hypothesis of the assembly.
-/

open Classical

namespace Fresh.NStarSixRotation

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix

/-- **Stretch to 5-set.**  `[t₀, t₁]` inside reading 1's `W₀`, readings `a`, `b` on single good
arcs over the whole window, window length ≥ `1/(3·b)`, `c ≥ 5·b`, `d ≥ c`: the 5-set is
`1/6`-clear in range. -/
theorem stretch4 {a b c d t₀ t₁ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc5 : 5 * b ≤ c)
    (hcd : c ≤ d) (hr1 : 1 / 6 ≤ t₀) (hr2 : t₁ ≤ 5 / 6) (ht01 : t₀ ≤ t₁)
    (haa : ∃ n : ℤ, (n : ℝ) + 1 / 6 ≤ a * t₀ ∧ a * t₁ ≤ (n : ℝ) + 5 / 6)
    (hba : ∃ m : ℤ, (m : ℝ) + 1 / 6 ≤ b * t₀ ∧ b * t₁ ≤ (m : ℝ) + 5 / 6)
    (hlen : 1 / (3 * b) ≤ t₁ - t₀) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  obtain ⟨na, ha1, ha2⟩ := haa
  obtain ⟨mb, hb1, hb2⟩ := hba
  -- c sweeps ≥ 5/3 over the window: a whole c-good arc inside
  have hcsw : 5 / 3 ≤ c * t₁ - c * t₀ := by
    have hd2 : c * t₁ - c * t₀ = c * (t₁ - t₀) := by ring
    rw [hd2]
    have h2 : c * (t₁ - t₀) ≥ 5 * b * (t₁ - t₀) :=
      mul_le_mul_of_nonneg_right hc5 (by linarith)
    have h3 : 5 * b * (t₁ - t₀) ≥ 5 * b * (1 / (3 * b)) :=
      mul_le_mul_of_nonneg_left hlen (by linarith)
    have h1 : (5 : ℝ) * b * (1 / (3 * b)) = 5 / 3 := by field_simp
    linarith [h2, h3, h1]
  obtain ⟨k, hk1, hk2⟩ := contains_arc6 (y₀ := c * t₀) (y₁ := c * t₁) hcsw
  set t₂ := ((k : ℝ) + 1 / 6) / c with ht₂def
  set t₃ := ((k : ℝ) + 5 / 6) / c with ht₃def
  have ht0t2 : t₀ ≤ t₂ := by
    rw [ht₂def, le_div_iff₀ hc0]
    linarith [hk1]
  have ht3t1 : t₃ ≤ t₁ := by
    rw [ht₃def, div_le_iff₀ hc0]
    linarith [hk2]
  have ht23 : t₂ ≤ t₃ := by
    rw [ht₂def, ht₃def, div_le_div_iff₀ hc0 hc0]
    linarith
  have hct2 : c * t₂ = (k : ℝ) + 1 / 6 := by rw [ht₂def]; field_simp
  have hct3 : c * t₃ = (k : ℝ) + 5 / 6 := by rw [ht₃def]; field_simp
  have hlen2 : 2 / (3 * c) ≤ t₃ - t₂ := by
    have e : t₃ - t₂ = 2 / (3 * c) := by rw [ht₃def, ht₂def]; field_simp; ring
    rw [e]
  have ha2lo : a * t₀ ≤ a * t₂ := mul_le_mul_of_nonneg_left ht0t2 (le_of_lt ha)
  have ha3hi : a * t₃ ≤ a * t₁ := mul_le_mul_of_nonneg_left ht3t1 (le_of_lt ha)
  have hb2lo : b * t₀ ≤ b * t₂ := mul_le_mul_of_nonneg_left ht0t2 (le_of_lt hb0)
  have hb3hi : b * t₃ ≤ b * t₁ := mul_le_mul_of_nonneg_left ht3t1 (le_of_lt hb0)
  refine top_sweep6 hd0 ht23 (top_len hc0 hcd hlen2) ?_ ?_
  · refine clear_win_bounds ht23 ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> linarith
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h <;> subst h
      · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨na, by linarith [ha1, ha2lo], by linarith [ha2, ha3hi]⟩
      · exact ⟨mb, by linarith [hb1, hb2lo], by linarith [hb2, hb3hi]⟩
      · exact ⟨k, by rw [hct2], by rw [hct3]⟩
  · intro t ht2 ht3
    exact Or.inl ⟨by linarith, by linarith⟩

#print axioms stretch4

set_option maxHeartbeats 4000000 in
/-- **Arc stretch (level 6).**  Arc `n` of `a` inside `W₀`; phase window at `m`; `c ≥ 5·b`,
`d ≥ c`. -/
theorem arc_stretch6 {a b c d : ℝ} {n m : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc5 : 5 * b ≤ c) (hcd : c ≤ d)
    (hn1 : (a - 1) / 6 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 5 * (a - 1) / 6)
    (hm1 : 6 * a * m - 2 * (b - a) ≤ b * (6 * n + 1))
    (hm2 : b * (6 * n + 1) ≤ a * (6 * m + 3)) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by linarith
  have hα0 : 0 ≤ b - a := by linarith
  set θ₀ := (6 * n + 1 : ℝ) / (6 * a) with hθ₀def
  set θ₁ := (6 * n + 5 : ℝ) / (6 * a) with hθ₁def
  have hθ0 : 1 / 6 ≤ θ₀ := by
    have h6 : (a : ℝ) ≤ 6 * n + 1 := by linarith [hn1]
    rw [hθ₀def]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * a)).mpr (by linarith [h6])
  have hθ1 : θ₁ ≤ 5 / 6 := by
    have h7 : (6 : ℝ) * n + 5 ≤ 5 * a := by linarith [hn2]
    rw [hθ₁def]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * a)).mpr (by linarith [h7])
  have hθd : θ₀ + 2 / (3 * a) = θ₁ := by
    rw [hθ₀def, hθ₁def]
    have e : (6 * n + 1 : ℝ) / (6 * a) + 2 / (3 * a) = (6 * n + 5 : ℝ) / (6 * a) := by
      field_simp
      ring
    rw [e]
  have haθ0 : a * θ₀ = (n : ℝ) + 1 / 6 := by
    rw [hθ₀def]
    field_simp
  have haθ1 : a * θ₁ = (n : ℝ) + 5 / 6 := by
    rw [hθ₁def]
    field_simp
  have hL2 : b * θ₀ ≤ (m : ℝ) + 1 / 2 := by
    rw [hθ₀def, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 6 * a)]
    have e : ((m : ℝ) + 1 / 2) * (6 * a) = 6 * a * m + 3 * a := by ring
    rw [e]
    linarith [hm2]
  have hL1comb : (m : ℝ) + 2 / 3 ≤ b * θ₀ + 2 * b / (3 * a) := by
    have hL1raw : (m : ℝ) - (b - a) / (3 * a) ≤ b * θ₀ := by
      rw [hθ₀def, mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 6 * a)]
      have e : ((m : ℝ) - (b - a) / (3 * a)) * (6 * a) = 6 * a * m - 2 * (b - a) := by
        field_simp
        ring
      rw [e]
      linarith [hm1]
    have hcomb : (2 : ℝ) / 3 ≤ 2 * b / (3 * a) - (b - a) / (3 * a) := by
      have e : 2 * b / (3 * a) - (b - a) / (3 * a) = (b + a) / (3 * a) := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * a)]
      have e2 : (2 : ℝ) / 3 * (3 * a) = 2 * a := by field_simp
      rw [e2]
      linarith
    linarith [hL1raw, hcomb]
  have hb3 : (2 : ℝ) / 3 ≤ 2 * b / (3 * a) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * a)]
    have e : (2 : ℝ) / 3 * (3 * a) = 2 * a := by field_simp
    rw [e]
    linarith [hab]
  have hrw : (1 : ℝ) / (3 * b) = (1 / 3) / b := by ring
  have hbθ1 : (b : ℝ) * θ₁ = b * θ₀ + 2 * b / (3 * a) := by
    rw [← hθd]
    ring
  rcases le_or_gt (b * θ₀) ((m : ℝ) + 1 / 6) with hLm | hLm
  · rcases le_or_gt ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) with hR | hR
    · have hnum : (1 : ℝ) / 3 ≤ (m : ℝ) + 5 / 6 - ((m : ℝ) + 1 / 6) := by linarith
      refine stretch4 (t₀ := max (b * θ₀) ((m : ℝ) + 1 / 6) / b) (t₁ := min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b) ha hab hbc hc5 hcd ?_ ?_ ?_ ⟨n, ?_, ?_⟩ ⟨m, ?_, ?_⟩ ?_
      · rw [le_div_iff₀ hb0]
        have hb6 : (b : ℝ) * (1 / 6) ≤ b * θ₀ := mul_le_mul_of_nonneg_left hθ0 hb0.le
        linarith [hb6, le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
      · rw [div_le_iff₀ hb0]
        have hb6 : b * θ₁ ≤ (b : ℝ) * (5 / 6) := mul_le_mul_of_nonneg_left hθ1 hb0.le
        linarith [hb6, hbθ1, min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [div_le_div_iff₀ hb0 hb0, max_eq_right hLm, min_eq_left hR]
        have hzero : (0 : ℝ) ≤ (m : ℝ) + 5 / 6 - ((m : ℝ) + 1 / 6) := by linarith
        linarith [hzero]
      · have hge : θ₀ ≤ max (b * θ₀) ((m : ℝ) + 1 / 6) / b := by
          rw [le_div_iff₀ hb0]
          linarith [le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
        have h2 := mul_le_mul_of_nonneg_left hge (le_of_lt ha)
        rw [haθ0] at h2
        exact h2
      · have hle : min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b ≤ θ₁ := by
          rw [div_le_iff₀ hb0]
          have hbL : (b : ℝ) * θ₁ = b * θ₀ + 2 * b / (3 * a) := by
            rw [← hθd]
            ring
          linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)), hbL]
        have h2 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
        rw [haθ1] at h2
        exact h2
      · have hbL : b * (max (b * θ₀) ((m : ℝ) + 1 / 6) / b)
            = max (b * θ₀) ((m : ℝ) + 1 / 6) := mul_div_cancel₀ _ hb0.ne'
        rw [hbL]
        linarith [le_max_right (b * θ₀) ((m : ℝ) + 1 / 6)]
      · have hbR : b * (min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b)
            = min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) := mul_div_cancel₀ _ hb0.ne'
        rw [hbR]
        linarith [min_le_left ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [hrw, min_eq_left hR, max_eq_right hLm, div_sub_div_same,
          div_le_div_iff₀ hb0 hb0]
        exact mul_le_mul_of_nonneg_right hnum hb0.le
    · have hnum : (1 : ℝ) / 3 ≤ b * θ₀ + 2 * b / (3 * a) - ((m : ℝ) + 1 / 6) := by
        linarith [hL1comb]
      refine stretch4 (t₀ := max (b * θ₀) ((m : ℝ) + 1 / 6) / b) (t₁ := min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b) ha hab hbc hc5 hcd ?_ ?_ ?_ ⟨n, ?_, ?_⟩ ⟨m, ?_, ?_⟩ ?_
      · rw [le_div_iff₀ hb0]
        have hb6 : (b : ℝ) * (1 / 6) ≤ b * θ₀ := mul_le_mul_of_nonneg_left hθ0 hb0.le
        linarith [hb6, le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
      · rw [div_le_iff₀ hb0]
        have hb6 : b * θ₁ ≤ (b : ℝ) * (5 / 6) := mul_le_mul_of_nonneg_left hθ1 hb0.le
        linarith [hb6, hbθ1, min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [div_le_div_iff₀ hb0 hb0, max_eq_right hLm, min_eq_right (le_of_lt hR)]
        have hzero : ((m : ℝ) + 1 / 6) ≤ b * θ₀ + 2 * b / (3 * a) := by
          linarith [hL1comb]
        exact mul_le_mul_of_nonneg_right hzero hb0.le
      · have hge : θ₀ ≤ max (b * θ₀) ((m : ℝ) + 1 / 6) / b := by
          rw [le_div_iff₀ hb0]
          linarith [le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
        have h2 := mul_le_mul_of_nonneg_left hge (le_of_lt ha)
        rw [haθ0] at h2
        exact h2
      · have hle : min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b ≤ θ₁ := by
          rw [div_le_iff₀ hb0]
          have hbL : (b : ℝ) * θ₁ = b * θ₀ + 2 * b / (3 * a) := by
            rw [← hθd]
            ring
          linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)), hbL]
        have h2 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
        rw [haθ1] at h2
        exact h2
      · have hbL : b * (max (b * θ₀) ((m : ℝ) + 1 / 6) / b)
            = max (b * θ₀) ((m : ℝ) + 1 / 6) := mul_div_cancel₀ _ hb0.ne'
        rw [hbL]
        linarith [le_max_right (b * θ₀) ((m : ℝ) + 1 / 6)]
      · have hbR : b * (min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b)
            = min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) := mul_div_cancel₀ _ hb0.ne'
        rw [hbR]
        linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [hrw, min_eq_right (le_of_lt hR), max_eq_right hLm,
          div_sub_div_same, div_le_div_iff₀ hb0 hb0]
        exact mul_le_mul_of_nonneg_right hnum hb0.le
  · rcases le_or_gt ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) with hR | hR
    · have hnum : (1 : ℝ) / 3 ≤ (m : ℝ) + 5 / 6 - b * θ₀ := by linarith [hL2]
      refine stretch4 (t₀ := max (b * θ₀) ((m : ℝ) + 1 / 6) / b) (t₁ := min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b) ha hab hbc hc5 hcd ?_ ?_ ?_ ⟨n, ?_, ?_⟩ ⟨m, ?_, ?_⟩ ?_
      · rw [le_div_iff₀ hb0]
        have hb6 : (b : ℝ) * (1 / 6) ≤ b * θ₀ := mul_le_mul_of_nonneg_left hθ0 hb0.le
        linarith [hb6, le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
      · rw [div_le_iff₀ hb0]
        have hb6 : b * θ₁ ≤ (b : ℝ) * (5 / 6) := mul_le_mul_of_nonneg_left hθ1 hb0.le
        linarith [hb6, hbθ1, min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · have hmid : (m : ℝ) + 1 / 2 ≤ (m : ℝ) + 5 / 6 := by norm_num
        rw [div_le_div_iff₀ hb0 hb0, max_eq_left (le_of_lt hLm), min_eq_left hR]
        exact mul_le_mul_of_nonneg_right (le_trans hL2 hmid) hb0.le
      · have hge : θ₀ ≤ max (b * θ₀) ((m : ℝ) + 1 / 6) / b := by
          rw [le_div_iff₀ hb0]
          linarith [le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
        have h2 := mul_le_mul_of_nonneg_left hge (le_of_lt ha)
        rw [haθ0] at h2
        exact h2
      · have hle : min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b ≤ θ₁ := by
          rw [div_le_iff₀ hb0]
          have hbL : (b : ℝ) * θ₁ = b * θ₀ + 2 * b / (3 * a) := by
            rw [← hθd]
            ring
          linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)), hbL]
        have h2 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
        rw [haθ1] at h2
        exact h2
      · have hbL : b * (max (b * θ₀) ((m : ℝ) + 1 / 6) / b)
            = max (b * θ₀) ((m : ℝ) + 1 / 6) := mul_div_cancel₀ _ hb0.ne'
        rw [hbL]
        linarith [le_max_right (b * θ₀) ((m : ℝ) + 1 / 6)]
      · have hbR : b * (min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b)
            = min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) := mul_div_cancel₀ _ hb0.ne'
        rw [hbR]
        linarith [min_le_left ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [hrw, min_eq_left hR, max_eq_left (le_of_lt hLm), div_sub_div_same,
          div_le_div_iff₀ hb0 hb0]
        exact mul_le_mul_of_nonneg_right hnum hb0.le
    · have hnum : (2 : ℝ) / 3 ≤ b * θ₀ + 2 * b / (3 * a) - b * θ₀ := by
        linarith [hb3]
      refine stretch4 (t₀ := max (b * θ₀) ((m : ℝ) + 1 / 6) / b) (t₁ := min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b) ha hab hbc hc5 hcd ?_ ?_ ?_ ⟨n, ?_, ?_⟩ ⟨m, ?_, ?_⟩ ?_
      · rw [le_div_iff₀ hb0]
        have hb6 : (b : ℝ) * (1 / 6) ≤ b * θ₀ := mul_le_mul_of_nonneg_left hθ0 hb0.le
        linarith [hb6, le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
      · rw [div_le_iff₀ hb0]
        have hb6 : b * θ₁ ≤ (b : ℝ) * (5 / 6) := mul_le_mul_of_nonneg_left hθ1 hb0.le
        linarith [hb6, hbθ1, min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [div_le_div_iff₀ hb0 hb0, max_eq_left (le_of_lt hLm), min_eq_right (le_of_lt hR)]
        have hzero : (b : ℝ) * θ₀ ≤ b * θ₀ + 2 * b / (3 * a) := by linarith [hb3]
        exact mul_le_mul_of_nonneg_right hzero hb0.le
      · have hge : θ₀ ≤ max (b * θ₀) ((m : ℝ) + 1 / 6) / b := by
          rw [le_div_iff₀ hb0]
          linarith [le_max_left (b * θ₀) ((m : ℝ) + 1 / 6)]
        have h2 := mul_le_mul_of_nonneg_left hge (le_of_lt ha)
        rw [haθ0] at h2
        exact h2
      · have hle : min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b ≤ θ₁ := by
          rw [div_le_iff₀ hb0]
          have hbL : (b : ℝ) * θ₁ = b * θ₀ + 2 * b / (3 * a) := by
            rw [← hθd]
            ring
          linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)), hbL]
        have h2 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
        rw [haθ1] at h2
        exact h2
      · have hbL : b * (max (b * θ₀) ((m : ℝ) + 1 / 6) / b)
            = max (b * θ₀) ((m : ℝ) + 1 / 6) := mul_div_cancel₀ _ hb0.ne'
        rw [hbL]
        linarith [le_max_right (b * θ₀) ((m : ℝ) + 1 / 6)]
      · have hbR : b * (min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) / b)
            = min ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a)) := mul_div_cancel₀ _ hb0.ne'
        rw [hbR]
        linarith [min_le_right ((m : ℝ) + 5 / 6) (b * θ₀ + 2 * b / (3 * a))]
      · rw [hrw, min_eq_right (le_of_lt hR), max_eq_left (le_of_lt hLm),
          div_sub_div_same, div_le_div_iff₀ hb0 hb0]
        have h3 : (1 : ℝ) / 3 ≤ b * θ₀ + 2 * b / (3 * a) - b * θ₀ := by
          linarith [hnum]
        exact mul_le_mul_of_nonneg_right h3 hb0.le
#print axioms arc_stretch6

/-- **Arc phase.**  The phase form `b(6n+1) = 6a(n+g)` with `g ∈ [k − α/3, k + 1/2]` gives
`arc_stretch6` at `(n, n+k)`. -/
theorem arc_phase6 {a b c d α g : ℝ} (n k : ℤ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc5 : 5 * b ≤ c) (hcd : c ≤ d) (hα : a * α = b - a)
    (hn1 : (a - 1) / 6 ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ 5 * (a - 1) / 6)
    (hg : b * (6 * n + 1) = 6 * a * ((n : ℝ) + g))
    (hlo : (k : ℝ) - α / 3 ≤ g) (hhi : g ≤ (k : ℝ) + 1 / 2) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have hba0 : 0 ≤ b - a := by linarith
  have hα0 : 0 ≤ α := by
    by_contra hq
    push_neg at hq
    have h1 : a * α < a * 0 := mul_lt_mul_of_pos_left hq ha
    linarith [h1, hα, hba0]
  refine arc_stretch6 (m := n + k) ha hab hbc hc5 hcd hn1 hn2 ?_ ?_
  · have hcast : ((n + k : ℤ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
    have h6 : (0 : ℝ) ≤ 6 * a * (g - (k : ℝ)) + 2 * (b - a) := by
      have h1 : 0 ≤ a * (6 * (g - (k : ℝ)) + 2 * α) := by
        refine mul_nonneg (le_of_lt ha) ?_
        have h2 := mul_le_mul_of_nonneg_left (show (-α / 3 : ℝ) ≤ g - k by linarith)
          (show (0 : ℝ) ≤ 6 by norm_num)
        linarith
      have e2 : a * (6 * (g - (k : ℝ)) + 2 * α) = 6 * a * (g - (k : ℝ)) + 2 * (b - a) := by
        have h2 : (2 : ℝ) * (b - a) = 2 * (a * α) := by rw [hα]
        rw [h2]
        ring
      linarith [h1, e2]
    have hgoal : 6 * a * ((n : ℝ) + (k : ℝ)) - 2 * (b - a) ≤ 6 * a * ((n : ℝ) + g) := by
      linarith
    rw [hcast]
    linarith [hgoal, hg]
  · have hcast : ((n + k : ℤ) : ℝ) = (n : ℝ) + (k : ℝ) := by push_cast; ring
    have h2 : (6 : ℝ) * a * (g - (k : ℝ)) ≤ 3 * a := by
      have h3 := mul_le_mul_of_nonneg_left (show g - (k : ℝ) ≤ 1 / 2 by linarith)
        (show (0 : ℝ) ≤ 6 * a by positivity)
      linarith
    have hgoal : b * (6 * n + 1) ≤ 6 * a * ((n : ℝ) + (k : ℝ)) + 3 * a := by
      linarith [hg, h2]
    rw [hcast]
    have e : a * (6 * ((n : ℝ) + (k : ℝ)) + 3) = 6 * a * ((n : ℝ) + (k : ℝ)) + 3 * a := by
      ring
    rw [e]
    exact hgoal

#print axioms arc_phase6

/-- **Rotation, low (level 6).**  `a ≥ 5/2`, `(b−a)(a+6) ≤ 2a`, `c ≥ 5·b`: the phase at the first
in-range arc `n₀ = ⌈(a−1)/6⌉` is already in the window at `k = 0`. -/
theorem rotation_low6 {a b c d : ℝ} (ha : 5 / 2 ≤ a) (hab : a ≤ b) (hd : (b - a) * (a + 6) ≤ 2 * a)
    (hbc : b ≤ c) (hc5 : 5 * b ≤ c) (hcd : c ≤ d) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have ha0 : 0 < a := by linarith
  have hα0 : 0 ≤ b - a := by linarith
  set n := ⌈(a - 1) / 6⌉ with hndef
  have hn1 : (a - 1) / 6 ≤ (n : ℝ) := Int.le_ceil _
  have hn2 : (n : ℝ) ≤ 5 * (a - 1) / 6 := by
    have h55 : (a + 5) / 6 ≤ 5 * (a - 1) / 6 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6)]
      nlinarith
    have hlt : (n : ℝ) < (a + 5) / 6 := by
      have e : (a + 5 : ℝ) / 6 = (a - 1) / 6 + 1 := by ring
      rw [e]
      linarith [Int.ceil_lt_add_one ((a - 1) / 6)]
    exact le_of_lt (lt_of_lt_of_le hlt h55)
  have h6n : (6 : ℝ) * n + 1 ≤ a + 6 := by
    have hlt : (n : ℝ) < (a + 5) / 6 := by
      have e : (a + 5 : ℝ) / 6 = (a - 1) / 6 + 1 := by ring
      rw [e]
      linarith [Int.ceil_lt_add_one ((a - 1) / 6)]
    linarith
  set α := (b - a) / a with hαdef
  set g := 1 / 6 + (b - a) * (6 * n + 1) / (6 * a) with hgdef
  have hα : a * α = b - a := by rw [hαdef]; field_simp
  have hg : b * (6 * n + 1) = 6 * a * ((n : ℝ) + g) := by
    rw [hgdef]
    have hb : b = a + (b - a) := by linarith
    rw [hb]
    field_simp
    ring
  refine arc_phase6 n 0 ha0 hab hbc hc5 hcd hα hn1 hn2 hg ?_ ?_
  · have hbige : (0 : ℝ) ≤ (b - a) / a := div_nonneg hα0 (le_of_lt ha0)
    have hge : (0 : ℝ) ≤ (b - a) * (6 * n + 1) / (6 * a) := by
      apply div_nonneg (mul_nonneg hα0 (by linarith)) (by positivity)
    rw [hgdef]
    linarith [hge, hbige]
  · have hkey : (b - a) * (6 * n + 1) ≤ 2 * a := by
      have h1 : (b - a) * (6 * n + 1) ≤ (b - a) * (a + 6) :=
        mul_le_mul_of_nonneg_left h6n hα0
      linarith [h1, hd]
    have hkey2 : (b - a) * (6 * n + 1) / (6 * a) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 6 * a)]
      nlinarith [hkey]
    rw [hgdef]
    have hkey3 : 1 / 6 + (b - a) * (6 * n + 1) / (6 * a) ≤ 1 / 2 := by
      linarith [hkey2]
    simpa using hkey3

#print axioms rotation_low6

set_option maxHeartbeats 4000000 in
/-- **Rotation, high (level 6), forward regime.**  `a ≥ 5/2`, `b > a`, `4(b−a) ≤ 3a` (α ≤ 3/4),
budget `(4a−20)(b−a) ≥ 3a`, `c ≥ 5·b`. -/
theorem rotation_high6 {a b c d : ℝ} (ha : 5 / 2 ≤ a) (hab : a ≤ b)
    (hsl : 4 * (b - a) ≤ 3 * a) (hbud : (4 * a - 20) * (b - a) ≥ 3 * a)
    (hbc : b ≤ c) (hc5 : 5 * b ≤ c) (hcd : c ≤ d) :
    ClearInRange 6 (insert d ({1, a, b, c} : Finset ℝ)) := by
  have ha0 : 0 < a := by linarith
  have hα0 : 0 < b - a := by
    rcases eq_or_lt_of_le hab with heq | hpos
    · rw [heq] at hbud
      linarith [hbud, ha0]
    · exact sub_pos.mpr hpos
  have h420 : (0 : ℝ) < 4 * a - 20 := by
    rcases lt_or_ge (4 * a - 20) 0 with hneg | hnge
    · have h2 : (4 * a - 20 : ℝ) * (b - a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le hα0.le
      linarith [h2, hbud, ha0]
    · rcases eq_or_lt_of_le hnge with heq | hpos2
      · rw [← heq] at hbud
        linarith [hbud, ha0]
      · exact hpos2
  have hb1 : a < b := by linarith
  set n₀ := ⌈(a - 1) / 6⌉ with hn₀def
  have hn01 : (a - 1) / 6 ≤ (n₀ : ℝ) := Int.le_ceil _
  have hn02 : (n₀ : ℝ) ≤ 5 * (a - 1) / 6 := by
    have h55 : (a + 5) / 6 ≤ 5 * (a - 1) / 6 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 6)]
      nlinarith
    have hlt : (n₀ : ℝ) < (a + 5) / 6 := by
      have e : (a + 5 : ℝ) / 6 = (a - 1) / 6 + 1 := by ring
      rw [e]
      linarith [Int.ceil_lt_add_one ((a - 1) / 6)]
    exact le_of_lt (lt_of_lt_of_le hlt h55)
  set n₁ := ⌊5 * (a - 1) / 6⌋ with hn₁def
  have hn11 : (n₁ : ℝ) ≤ 5 * (a - 1) / 6 := Int.floor_le _
  have hn13 : (n₁ : ℝ) > (5 : ℝ) * (a - 1) / 6 - 1 := by
    have h := Int.lt_floor_add_one ((5 : ℝ) * (a - 1) / 6)
    linarith
  have hnB : (n₁ : ℝ) - (n₀ : ℝ) ≥ (2 * a - 8) / 3 := by
    have hn02' : (n₀ : ℝ) ≤ (a - 1) / 6 + 1 := by
      have h := Int.le_ceil ((a - 1) / 6)
      have e : (a + 5 : ℝ) / 6 = (a - 1) / 6 + 1 := by ring
      linarith [Int.ceil_lt_add_one ((a - 1) / 6), h]
    linarith [hn13, hn02']
  -- the phase at n₀
  set α := (b - a) / a with hαdef
  set g₀ := 1 / 6 + (b - a) * (6 * n₀ + 1) / (6 * a) with hg₀def
  have hα : a * α = b - a := by rw [hαdef]; field_simp
  have hαpos : 0 < α := div_pos hα0 ha0
  have hα34 : α ≤ 3 / 4 := by
    rw [hαdef, div_le_iff₀ ha0]
    linarith
  have hbudα : 3 ≤ (4 * a - 20) * α := by
    have hαform : 3 * a ≤ (4 * a - 20) * (b - a) := by linarith [hbud]
    have hh : (4 * a - 20) * α * a = (4 * a - 20) * (b - a) := by
      rw [mul_assoc, mul_comm α a, ← hα]
    have hαform2 : 3 * a ≤ (4 * a - 20) * α * a := by linarith [hbud, hh]
    exact le_of_mul_le_mul_right hαform2 ha0
  have hg₀ : b * (6 * n₀ + 1) = 6 * a * ((n₀ : ℝ) + g₀) := by
    rw [hg₀def]
    have hb : b = a + (b - a) := by linarith
    rw [hb]
    field_simp
    ring
  set K := ⌊g₀⌋ with hKdef
  have hK1 : (K : ℝ) ≤ g₀ := Int.floor_le _
  have hK2 : g₀ < (K : ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt (g₀ - (K : ℝ)) (1 / 2) with c1 | c1
  · exact arc_phase6 n₀ K ha0 (le_of_lt hb1) hbc hc5 hcd hα hn01 hn02 hg₀ (by linarith)
      (by linarith)
  rcases le_or_gt (1 - α / 3) (g₀ - (K : ℝ)) with c2 | c2
  · refine arc_phase6 n₀ (K + 1) ha0 (le_of_lt hb1) hbc hc5 hcd hα hn01 hn02 hg₀
      (show (((K + 1 : ℤ) : ℝ)) - α / 3 ≤ g₀ by push_cast; linarith [c2])
      (show g₀ ≤ (((K + 1 : ℤ) : ℝ)) + 1 / 2 by push_cast; linarith [hK2])
  · -- the walk: X ∈ (0, 1/2 − α/3], j = ⌈X/α⌉
    have hX0 : 0 < 1 - α / 3 - (g₀ - (K : ℝ)) := by linarith
    have hX1 : 1 - α / 3 - (g₀ - (K : ℝ)) ≤ 1 / 2 - α / 3 := by linarith
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌈(1 - α / 3 - (g₀ - (K : ℝ))) / α⌉ := ⟨_, rfl⟩
    have hj1 : (1 - α / 3 - (g₀ - (K : ℝ))) / α ≤ (j : ℝ) := hj ▸ Int.le_ceil _
    have hj2 : (j : ℝ) < (1 - α / 3 - (g₀ - (K : ℝ))) / α + 1 := by
      rw [hj]
      exact Int.ceil_lt_add_one _
    have hjα1 : 1 - α / 3 - (g₀ - (K : ℝ)) ≤ (j : ℝ) * α := by
      have hX : (1 - α / 3 - (g₀ - (K : ℝ))) / α * α
          = 1 - α / 3 - (g₀ - (K : ℝ)) :=
        div_mul_cancel₀ _ hαpos.ne'
      rw [← hX]
      exact mul_le_mul_of_nonneg_right hj1 hαpos.le
    have hjα2 : (j : ℝ) * α < 1 - α / 3 - (g₀ - (K : ℝ)) + α := by
      have h1 := mul_lt_mul_of_pos_right hj2 hαpos
      rw [add_mul, div_mul_cancel₀ _ hαpos.ne', one_mul] at h1
      exact h1
    have hjα2' : (j : ℝ) * α ≤ 1 / 2 + 2 * α / 3 := by linarith [hjα2, hX1]
    -- the arc budget: exactly tight (3 ≤ 4α(a−5) forces j ≤ n₁ − n₀)
    have hb4' : (3 : ℝ) ≤ 4 * a * α - 20 * α := by
      have hbe : (4 * a - 20) * α = 4 * a * α - 20 * α := by ring
      rw [hbe] at hbudα
      linarith [hbudα]
    have hjB : j ≤ n₁ - n₀ := by
      have h3j : (3 : ℝ) * j * α ≤ (2 : ℝ) * a * α - 8 * α := by
        have hL : (3 : ℝ) * ((j : ℝ) * α) ≤ 3 * ((1 : ℝ) / 2 + 2 * α / 3) :=
          mul_le_mul_of_nonneg_left hjα2' (by norm_num : (0 : ℝ) ≤ 3)
        have hR : (3 : ℝ) / 2 + 2 * α ≤ (2 : ℝ) * a * α - 8 * α := by
          linarith [hb4']
        have e : (3 : ℝ) * ((j : ℝ) * α) = 3 * j * α := by ring
        rw [e] at hL
        linarith [hL, hR]
      have hL : (3 : ℝ) * (j : ℝ) * α ≤ (2 * a - 8) * α := by
        have hA : (3 : ℝ) * (j : ℝ) * α = 3 * ((j : ℝ) * α) := by ring
        have hB : (2 : ℝ) * a * α - 8 * α = (2 * a - 8) * α := by ring
        have hC : (3 : ℝ) * ((j : ℝ) * α) ≤ (2 : ℝ) * a * α - 8 * α := by
          linarith [hjα2', hb4']
        rw [hA, ← hB]
        exact hC
      have h3j : (3 : ℝ) * (j : ℝ) ≤ 2 * a - 8 := le_of_mul_le_mul_right hL hαpos
      have h3n : (2 : ℝ) * a - 8 ≤ 3 * (((n₁ - n₀ : ℤ) : ℝ)) := by
        rw [ge_iff_le] at hnB
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)] at hnB
        push_cast at hnB ⊢
        linarith [hnB]
      have hr : (3 : ℝ) * (j : ℝ) ≤ 3 * (((n₁ - n₀ : ℤ) : ℝ)) := by
        linarith [h3j, h3n]
      have hri : (3 : ℤ) * j ≤ 3 * (n₁ - n₀) := by
        exact_mod_cast hr
      omega
    -- the hit at (n₀ + j, K + 1)
    have haj : ((n₀ + j : ℤ) : ℝ) = (n₀ : ℝ) + (j : ℝ) := by push_cast; ring
    have hjpos : (0 : ℝ) ≤ (j : ℝ) := by
      have hdp : (0 : ℝ) < (1 - α / 3 - (g₀ - (K : ℝ))) / α := div_pos hX0 hαpos
      linarith [hdp, hj1]
    have hn1' : (a - 1) / 6 ≤ ((n₀ + j : ℤ) : ℝ) := by
      have hcast : (((n₀ + j : ℤ) : ℝ)) = (n₀ : ℝ) + (j : ℝ) := by push_cast; ring
      rw [hcast]
      linarith [hn01, hjpos]
    have hn2' : ((n₀ + j : ℤ) : ℝ) ≤ 5 * (a - 1) / 6 := by
      have h1 : (n₀ : ℝ) + (j : ℝ) ≤ (n₁ : ℝ) := by
        have hjc : ((j : ℤ) : ℝ) ≤ ((n₁ : ℤ) : ℝ) - ((n₀ : ℤ) : ℝ) := by
          exact_mod_cast hjB
        linarith [hjc]
      linarith [haj, h1, hn11]
    have hgfj : b * (6 * (n₀ + j) + 1)
        = 6 * a * (((n₀ + j : ℤ) : ℝ) + (g₀ + (j : ℝ) * α)) := by
      have e1 : b * (6 * (n₀ + j) + 1) = b * (6 * n₀ + 1) + 6 * (j : ℝ) * b := by
        push_cast
        ring
      rw [e1, hg₀, hg₀def]
      have eb : b = a + a * α := by linarith [hα]
      rw [eb]
      push_cast
      ring
    refine arc_phase6 (n := n₀ + j) (k := K + 1) (α := α) (g := g₀ + (j : ℝ) * α)
      ha0 (le_of_lt hb1) hbc hc5 hcd hα hn1' hn2'
      (show b * (6 * ((n₀ + j : ℤ) : ℝ) + 1)
          = 6 * a * (((n₀ + j : ℤ) : ℝ) + (g₀ + (j : ℝ) * α)) from by
            push_cast at hgfj ⊢
            linarith [hgfj]) ?_ ?_
    · push_cast
      linarith [c2, hjα1]
    · push_cast
      have h4 : (g₀ - (↑K : ℝ)) + (j : ℝ) * α < 1 - α / 3 + α := by
        ring_nf
        linarith [hjα2]
      have h5 : 1 - α / 3 + α ≤ 3 / 2 := by linarith [hα34]
      linarith [h4, h5]

#print axioms rotation_high6

end Fresh.NStarSixRotation
