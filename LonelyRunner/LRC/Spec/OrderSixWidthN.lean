import LonelyRunner.LRC.Spec.OrderSixLiftN

/-!
# Order six: the band chain (width branch)

2026-12-13.  Order-six programme (`docs/n8/lower/ORDER6_PLAN_v1.md`, step 2).  A reading `q` is clear at `R`
when `6k + 1 ≤ qR ≤ 6k + 5`; its closed clear bands have length `4/q` and start every `6/q`.

* `full_band` — a closed interval of length `≥ 10/q` contains a whole clear band of `q`.
* `chain_cd` — if `1` and `b` are clear on `[u, v] ⊆ [1, 5]`, `v − u ≥ 10/c` and `5c ≤ 2d`, then a whole band of
  `c` lies in `[u, v]`, a whole band of `d` in it, and an `e`-clear instant in that (`e ≥ d`): some `R ∈ [1, 5)`
  has `{1, b, c, d, e}` lonely at `R/6`.
* `six_wide_high` (`5/2 ≤ b`, `5b ≤ 2c`, `5c ≤ 2d`) and `six_wide_low` (`10/c ≤ 5/b − 1`, which forces `b < 5`,
  `5c ≤ 2d`): the two instances, with `[u, v]` a whole band of `b`, or `[1, 5/b]`.

Existence and the landing (via `landed6_of_clear`), not the cascade's word.  No `sorry`, no `native_decide`,
no new axioms.
-/

namespace LRC.SpecN.OrderSixWidth

open ConstructionN MomentIterationN OrderSixLift

/-- A closed interval of length `≥ 10/q` contains a whole clear band of `q`. -/
theorem full_band {q u v : ℝ} (hq : 0 < q) (hw : 10 / q ≤ v - u) :
    ∃ j : ℤ, u ≤ (6 * j + 1) / q ∧ (6 * j + 5) / q ≤ v := by
  set j : ℤ := ⌈(q * u - 1) / 6⌉ with hj
  have h1 : (q * u - 1) / 6 ≤ j := Int.le_ceil _
  have h2 : (j : ℝ) < (q * u - 1) / 6 + 1 := Int.ceil_lt_add_one _
  have hw' : 10 ≤ q * (v - u) := by
    have := mul_le_mul_of_nonneg_left hw hq.le
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  refine ⟨j, ?_, ?_⟩
  · rw [le_div_iff₀ hq]; linarith
  · rw [div_le_iff₀ hq]; nlinarith

/-- Inside a whole band of `q`, `q` is clear. -/
theorem band_mem {q R : ℝ} (hq : 0 < q) (j : ℤ) (h1 : (6 * j + 1) / q ≤ R) (h2 : R ≤ (6 * j + 5) / q) :
    6 * (j : ℝ) + 1 ≤ q * R ∧ q * R ≤ 6 * j + 5 := by
  rw [div_le_iff₀ hq] at h1; rw [le_div_iff₀ hq] at h2
  constructor <;> linarith

theorem chain_cd {b c d e u v : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hde : d ≤ e)
    (hu : 1 ≤ u) (hv : v ≤ 5)
    (hb' : ∀ R, u ≤ R → R ≤ v → ∃ k : ℤ, 6 * (k : ℝ) + 1 ≤ b * R ∧ b * R ≤ 6 * k + 5)
    (hw : 10 / c ≤ v - u) (hdc : 5 * c ≤ 2 * d) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  obtain ⟨j, hj1, hj2⟩ := full_band hc0 hw
  have hwd : 10 / d ≤ (6 * j + 5) / c - (6 * j + 1) / c := by
    rw [← sub_div, div_le_div_iff₀ hd0 hc0]; nlinarith
  obtain ⟨k, hk1, hk2⟩ := full_band hd0 hwd
  have hwe : 2 / e ≤ (6 * k + 5) / d - (6 * k + 1) / d := by
    rw [← sub_div, div_le_div_iff₀ he0 hd0]; nlinarith
  obtain ⟨R, hR1, hR2, m, hm1, hm2⟩ := exists_clear_before_six he0 hwe
  have hRc1 : (6 * j + 1) / c ≤ R := le_trans hk1 hR1
  have hRc2 : R ≤ (6 * j + 5) / c := le_trans hR2.le hk2
  have hRu : u ≤ R := le_trans hj1 hRc1
  have hRv : R ≤ v := le_trans hRc2 hj2
  obtain ⟨kb, hb1, hb2⟩ := hb' R hRu hRv
  obtain ⟨c1, c2⟩ := band_mem hc0 j hRc1 hRc2
  obtain ⟨d1, d2⟩ := band_mem hd0 k hR1 hR2.le
  refine ⟨R, by linarith, ?_, ?_⟩
  · -- `R < (6k+5)/d ≤ (6j+5)/c ≤ v ≤ 5`
    exact lt_of_lt_of_le hR2 (le_trans hk2 (le_trans hj2 hv))
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h <;> rw [h]
  · exact clear_six 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact clear_six kb hb1 hb2
  · exact clear_six j c1 c2
  · exact clear_six k d1 d2
  · exact clear_six m hm1 hm2

/-- `5/2 ≤ b`, `5b ≤ 2c`, `5c ≤ 2d`: a whole band of `b` in `[1, 5]` carries the chain. -/
theorem six_wide_high {b c d e : ℝ} (hb : 5 / 2 ≤ b) (hbc : 5 * b ≤ 2 * c) (hcd : 5 * c ≤ 2 * d)
    (hde : d ≤ e) : ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨j, hj1, hj2⟩ := full_band (u := 1) (v := 5) hb0 (by rw [div_le_iff₀ hb0]; linarith)
  refine chain_cd (u := (6 * j + 1) / b) (v := (6 * j + 5) / b) (by linarith) (by linarith)
    hde hj1 hj2 (fun R h1 h2 => ⟨j, band_mem hb0 j h1 h2⟩) ?_ hcd
  rw [← sub_div, div_le_div_iff₀ hc0 hb0]; nlinarith

/-- `1 ≤ b`, `10/c ≤ 5/b − 1`, `5c ≤ 2d`: the interval `[1, 5/b]` carries the chain. -/
theorem six_wide_low {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hw : 10 / c ≤ 5 / b - 1)
    (hcd : 5 * c ≤ 2 * d) (hde : d ≤ e) : ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hb0 : 0 < b := by linarith
  refine chain_cd (u := 1) (v := 5 / b) hb hbc hde le_rfl ?_ ?_ hw hcd
  · rw [div_le_iff₀ hb0]; nlinarith
  · intro R h1 h2
    refine ⟨0, by push_cast; nlinarith, ?_⟩
    rw [le_div_iff₀ hb0] at h2; push_cast; linarith

end LRC.SpecN.OrderSixWidth
