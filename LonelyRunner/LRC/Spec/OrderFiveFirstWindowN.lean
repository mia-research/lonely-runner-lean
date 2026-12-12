import LonelyRunner.LRC.Spec.OrderFiveWindowN
import LonelyRunner.LRC.Cascade.Flanks

/-!
# Order five: the first-window reductions (towards a native Lean proof of `R* < 4`)

2026-12-12.  Companion to `docs/n8/lower/ORDER5_LEAN_PLAN_v1.md`.

Readings in units of the slowest (`1 ≤ x`), `R = 5t`.  A reading `x` is clear at `R` when
`5j + 1 ≤ x R ≤ 5j + 4` for some integer `j`.

* `clear_of_band` — a band witness gives clearance at `t = R/5`.
* `lonely_of_bands` — band witnesses for every reading give `Lonely 5 ds (R/5)`.
* `exists_clear_before` — **the width lemma** (A4 of the A–D note): a closed interval `[u, v]` with
  `v − u ≥ 2/d` contains an instant `R` with `u ≤ R < v` at which reading `d` is clear.  So a common
  clear interval of the other readings of length `≥ 2/d` cannot be swallowed by `d`.
* `first_window_landing` — a clear instant in `[1, 4)` makes the cascade land in `[1/5, 4/5)`
  (from `window_of_place`, whose dependency closure does not contain `existenceAtN_five`;
  `experiments/n8/lower/order5_lean/order5_depclosure_v1.out`).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveFirstWindow

open ConstructionN MomentIterationN OrderFiveWindow

instance : Fact (2 ≤ 5) := ⟨by norm_num⟩

/-- A band witness for reading `x` at `R` gives clearance at `t = R/5`. -/
theorem clear_of_band {x R : ℝ} (j : ℤ) (h1 : 5 * j + 1 ≤ x * R) (h2 : x * R ≤ 5 * j + 4) :
    ((5 : ℕ) : ℝ)⁻¹ ≤ circDist (x * (R / 5)) := by
  have e : x * (R / 5) = (x * R / 5 - j) + (j : ℝ) := by ring
  rw [e]
  apply Flanks.circDist_ge_of_band (n := 5) j
  · rw [h5_eq]; linarith
  · rw [h5_eq]; linarith

/-- Band witnesses for every reading give loneliness at `R/5`. -/
theorem lonely_of_bands {ds : Finset ℝ} {R : ℝ}
    (h : ∀ x ∈ ds, ∃ j : ℤ, 5 * j + 1 ≤ x * R ∧ x * R ≤ 5 * j + 4) : Lonely 5 ds (R / 5) := by
  intro x hx
  obtain ⟨j, h1, h2⟩ := h x hx
  exact clear_of_band j h1 h2

/-- **The width lemma.**  If `v − u ≥ 2/d` then some `R ∈ [u, v)` has reading `d` clear. -/
theorem exists_clear_before {d u v : ℝ} (hd : 0 < d) (hw : 2 / d ≤ v - u) :
    ∃ R, u ≤ R ∧ R < v ∧ ∃ j : ℤ, 5 * j + 1 ≤ d * R ∧ d * R ≤ 5 * j + 4 := by
  set m : ℤ := ⌈(d * u - 4) / 5⌉ with hm
  have hm1 : (d * u - 4) / 5 ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (d * u - 4) / 5 + 1 := Int.ceil_lt_add_one _
  have hw' : 2 ≤ d * (v - u) := by
    have := mul_le_mul_of_nonneg_left hw hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  -- `m` is the least lap with `d·u ≤ 5m + 4`, so `d·u > 5m − 1`
  have hc : d * u ≤ 5 * m + 4 := by linarith
  · -- `u` itself is clear (lap `m`), or `d·u ∈ (5m − 1, 5m + 1)` and `(5m+1)/d` is within `2/d`
    by_cases hc1 : 5 * (m : ℝ) + 1 ≤ d * u
    · exact ⟨u, le_rfl, by nlinarith, m, hc1, hc⟩
    · refine ⟨(5 * m + 1) / d, ?_, ?_, m, ?_, ?_⟩
      · rw [le_div_iff₀ hd]; linarith
      · rw [div_lt_iff₀ hd]; nlinarith
      · rw [mul_div_cancel₀ _ hd.ne']
      · rw [mul_div_cancel₀ _ hd.ne']; linarith

/-- **First-window landing.**  A clear instant `R ∈ [1, 4)` makes the cascade from `R = 1` land at a
lonely fixed point below `R = 4`. -/
theorem first_window_landing {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) {R : ℝ} (hR1 : 1 ≤ R)
    (hR4 : R < 4) (hl : Lonely 5 ds (R / 5)) :
    ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5) ∧
      Lonely 5 ds ((move 5 ds)^[N] (1 / 5)) ∧ (move 5 ds)^[N] (1 / 5) < 4 / 5 :=
  window_of_place hge (by linarith) (by linarith) hl

end LRC.SpecN.OrderFiveFirstWindow
