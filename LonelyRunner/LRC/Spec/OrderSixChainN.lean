import LonelyRunner.LRC.Spec.OrderSixSlowN

/-!
# Order six: the piece lemma and the chain cones

2026-12-13.  Order-six programme (`docs/n8/lower/ORDER6_PLAN_v2.md`, steps 2 and 3).  A reading `q` is clear
at `R` when `6k + 1 ≤ qR ≤ 6k + 5`; its clear bands have length `4/q` and start every `6/q`.

* `piece` — a closed interval of length `≥ 2ℓ + 2/q` (`0 ≤ ℓ ≤ 4/q`) contains a closed sub-interval of length
  `ℓ` inside one clear band of `q`.
* `lift_interval` — order five (route C, `landed_sorted`) on `{1, p, q, r}` gives `S ∈ [6/5, 24/5)` with all
  four clear at order six on `|R − S| ≤ 1/(5r)`.
* Chain cones (each: some `R ∈ [1, 5)` with `{1, b, c, d, e}` lonely at `R/6`, and the landing):
  - `six_chain_direct` — `1` is clear on `[1, 5]`; nest a piece of `b` of length `ℓ_b = 2/c + 4/d + 8/e`, of `c`
    of length `ℓ_c = 2/d + 4/e`, of `d` of length `2/e`, then an `e`-clear instant: needs `ℓ_c ≤ 4/c`,
    `ℓ_b ≤ 4/b`, `2/b + 2ℓ_b ≤ 4`.
  - `six_chain_lift1` — the lift of `{1, b, b, b}` (length `2/(5b)`), then `c, d, e`:
    `1/(5b) ≥ 1/c + 2/d + 4/e` and `ℓ_c ≤ 4/c`.
  - `six_chain_lift2` — the lift of `{1, b, c, c}` (length `2/(5c)`), then `d, e`: `1/(5c) ≥ 1/d + 2/e`.

Every condition is linear in `x = 1/b`, `y = 1/c`, `z = 1/d`, `u = 1/e` and depends on the ratios only (the
direct cone also on `b`).  Existence and the landing, not the cascade's word.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderSixChain

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual OrderSixLift

/-- A closed interval of length `≥ 2ℓ + 2/q` holds a piece of length `ℓ` in one clear band of `q`. -/
theorem piece {q u v l : ℝ} (hq : 0 < q) (hl0 : 0 ≤ l) (hl : l ≤ 4 / q) (hw : 2 * l + 2 / q ≤ v - u) :
    ∃ a, u ≤ a ∧ a + l ≤ v ∧ ∃ j : ℤ, ∀ R, a ≤ R → R ≤ a + l →
      6 * (j : ℝ) + 1 ≤ q * R ∧ q * R ≤ 6 * j + 5 := by
  set m : ℤ := ⌈(q * u - 1) / 6⌉ with hm
  have h1 : (q * u - 1) / 6 ≤ m := Int.le_ceil _
  have h2 : (m : ℝ) < (q * u - 1) / 6 + 1 := Int.ceil_lt_add_one _
  have hl' : q * l ≤ 4 := by
    have := mul_le_mul_of_nonneg_left hl hq.le
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  have hw' : 2 * (q * l) + 2 ≤ q * v - q * u := by
    have := mul_le_mul_of_nonneg_left hw hq.le
    rw [mul_add, mul_div_cancel₀ _ hq.ne'] at this; nlinarith
  by_cases hc : (6 * (m : ℝ) + 1) - q * u ≤ q * l + 2
  · refine ⟨(6 * m + 1) / q, ?_, ?_, m, ?_⟩
    · rw [le_div_iff₀ hq]; linarith
    · have : (6 * (m : ℝ) + 1) / q + l = (6 * m + 1 + q * l) / q := by field_simp
      rw [this, div_le_iff₀ hq]; nlinarith
    · intro R hR1 hR2
      rw [div_le_iff₀ hq] at hR1
      have hR2' := mul_le_mul_of_nonneg_left hR2 hq.le
      rw [mul_add, mul_div_cancel₀ _ hq.ne'] at hR2'
      constructor <;> nlinarith
  · refine ⟨u, le_rfl, by nlinarith, m - 1, ?_⟩
    intro R hR1 hR2
    have e1 := mul_le_mul_of_nonneg_left hR1 hq.le
    have e2 := mul_le_mul_of_nonneg_left hR2 hq.le
    push_cast
    constructor <;> nlinarith

/-- Order five on `{1, p, q, r}`, lifted: all four clear at order six on `|R − S| ≤ 1/(5r)`. -/
theorem lift_interval {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    ∃ S, 6 / 5 ≤ S ∧ S < 24 / 5 ∧ ∀ R, |R - S| ≤ 1 / (5 * r) →
      ∀ w ∈ ({1, p, q, r} : Finset ℝ), ∃ k : ℤ, 6 * (k : ℝ) + 1 ≤ w * R ∧ w * R ≤ 6 * k + 5 := by
  obtain ⟨N, _, hl, hlt, _⟩ := landed_sorted hp hpq hqr
  set t := (move 5 ({1, p, q, r} : Finset ℝ))^[N] (1 / 5) with ht
  have ht1 : 1 / 5 ≤ t := iterate_ge _ _ N
  set R₅ := 5 * t with hR₅
  have hR₅1 : 1 ≤ R₅ := by rw [hR₅]; linarith
  have hR₅4 : R₅ < 4 := by rw [hR₅]; linarith
  refine ⟨6 / 5 * R₅, by linarith, by linarith, ?_⟩
  intro R hRS w hw
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, 5 * (k : ℝ) + 1 ≤ w * R₅ ∧ w * R₅ ≤ 5 * k + 4 := by
    apply band_of_lonely_five
    have : R₅ / 5 = t := by rw [hR₅]; ring
    rw [this]; exact hl w hw
  have hw' : 0 < w ∧ w ≤ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> constructor <;> linarith
  exact ⟨k, lift_band hw'.1 hw'.2 k k1 k2 hRS⟩

/-- From an interval where `1, b, c` are clear: a piece of `d` of length `2/e`, then an `e`-clear instant. -/
theorem tail_de {b c d e u v : ℝ} (hd : 0 < d) (hde : d ≤ e) (hu : 1 ≤ u) (hv : v ≤ 5)
    (hlow : ∀ R, u ≤ R → R ≤ v → ∀ w ∈ ({1, b, c} : Finset ℝ),
      ∃ k : ℤ, 6 * (k : ℝ) + 1 ≤ w * R ∧ w * R ≤ 6 * k + 5)
    (hw : 4 / e + 2 / d ≤ v - u) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have he : 0 < e := by linarith
  obtain ⟨a, ha1, ha2, j, hj⟩ := piece (q := d) (u := u) (v := v) (l := 2 / e) hd (by positivity)
    (by rw [div_le_div_iff₀ he hd]; nlinarith) (by rw [show (2 : ℝ) * (2 / e) = 4 / e by ring]; linarith)
  obtain ⟨R, hR1, hR2, m, hm1, hm2⟩ := exists_clear_before_six he (show 2 / e ≤ (a + 2 / e) - a by linarith)
  have hRu : u ≤ R := le_trans ha1 hR1
  have hRv : R ≤ v := by linarith
  refine ⟨R, by linarith, by linarith, ?_⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h | h | h
  · obtain ⟨k, k1, k2⟩ := hlow R hRu hRv 1 (by simp); rw [h]; exact clear_six k k1 k2
  · obtain ⟨k, k1, k2⟩ := hlow R hRu hRv b (by simp); rw [h]; exact clear_six k k1 k2
  · obtain ⟨k, k1, k2⟩ := hlow R hRu hRv c (by simp); rw [h]; exact clear_six k k1 k2
  · obtain ⟨k1, k2⟩ := hj R hR1 hR2.le; rw [h]; exact clear_six j k1 k2
  · rw [h]; exact clear_six m hm1 hm2

/-- From an interval where `1, b` are clear: a piece of `c` of length `2/d + 4/e`, then `tail_de`. -/
theorem tail_cde {b c d e u v : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hde : d ≤ e) (hu : 1 ≤ u) (hv : v ≤ 5)
    (hlow : ∀ R, u ≤ R → R ≤ v → ∀ w ∈ ({1, b} : Finset ℝ),
      ∃ k : ℤ, 6 * (k : ℝ) + 1 ≤ w * R ∧ w * R ≤ 6 * k + 5)
    (hlc : 2 / d + 4 / e ≤ 4 / c) (hw : 2 * (2 / d + 4 / e) + 2 / c ≤ v - u) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hd : 0 < d := by linarith
  have he : 0 < e := by linarith
  obtain ⟨a, ha1, ha2, j, hj⟩ := piece (q := c) (u := u) (v := v) (l := 2 / d + 4 / e) hc (by positivity) hlc hw
  refine tail_de (u := a) (v := a + (2 / d + 4 / e)) hd hde (by linarith) (by linarith) ?_ (by linarith)
  intro R h1 h2 w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h
  · exact hlow R (by linarith) (by linarith) w (by simp [h])
  · exact hlow R (by linarith) (by linarith) w (by simp [h])
  · rw [h]; exact ⟨j, hj R h1 h2⟩

theorem six_chain_direct {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hlc : 2 / d + 4 / e ≤ 4 / c) (hlb : 2 / c + 4 / d + 8 / e ≤ 4 / b)
    (htop : 2 / b + 2 * (2 / c + 4 / d + 8 / e) ≤ 4) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  obtain ⟨a, ha1, ha2, j, hj⟩ := piece (q := b) (u := 1) (v := 5) (l := 2 / c + 4 / d + 8 / e) hb0
    (by positivity) hlb (by linarith)
  refine tail_cde (u := a) (v := a + (2 / c + 4 / d + 8 / e)) hc0 hcd hde ha1 (by linarith) ?_ hlc
    (by have : 2 * (2 / d + 4 / e) + 2 / c = 2 / c + 4 / d + 8 / e := by ring
        linarith)
  intro R h1 h2 w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h
  · rw [h]; exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
  · rw [h]; exact ⟨j, hj R h1 h2⟩

theorem six_chain_lift1 {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hlc : 2 / d + 4 / e ≤ 4 / c) (hw : 1 / c + 2 / d + 4 / e ≤ 1 / (5 * b)) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨S, hS1, hS2, hS⟩ := lift_interval hb le_rfl le_rfl
  have hδ : 1 / (5 * b) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine tail_cde (u := S - 1 / (5 * b)) (v := S + 1 / (5 * b)) hc0 hcd hde (by linarith) (by linarith)
    ?_ hlc (by rw [show 2 * (2 / d + 4 / e) + 2 / c = 2 * (1 / c + 2 / d + 4 / e) by ring]; linarith)
  intro R h1 h2 w hw
  have hR : |R - S| ≤ 1 / (5 * b) := abs_le.mpr ⟨by linarith, by linarith⟩
  apply hS R hR w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  tauto

theorem six_chain_lift2 {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hw : 1 / d + 2 / e ≤ 1 / (5 * c)) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨S, hS1, hS2, hS⟩ := lift_interval hb hbc le_rfl
  have hδ : 1 / (5 * c) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine tail_de (u := S - 1 / (5 * c)) (v := S + 1 / (5 * c)) hd0 hde (by linarith) (by linarith)
    ?_ (by rw [show 4 / e + 2 / d = 2 * (1 / d + 2 / e) by ring]; linarith)
  intro R h1 h2 w hw
  have hR : |R - S| ≤ 1 / (5 * c) := abs_le.mpr ⟨by linarith, by linarith⟩
  apply hS R hR w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  tauto

theorem six_chain_direct_landed {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hlc : 2 / d + 4 / e ≤ 4 / c) (hlb : 2 / c + 4 / d + 8 / e ≤ 4 / b)
    (htop : 2 / b + 2 * (2 / c + 4 / d + 8 / e) ≤ 4) : Landed6 {1, b, c, d, e} := by
  obtain ⟨R, h1, h5, hl⟩ := six_chain_direct hb hbc hcd hde hlc hlb htop
  exact landed6_of_clear (pos5 hb hbc hcd hde) (by simp) h1 h5 hl

theorem six_chain_lift1_landed {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hlc : 2 / d + 4 / e ≤ 4 / c) (hw : 1 / c + 2 / d + 4 / e ≤ 1 / (5 * b)) :
    Landed6 {1, b, c, d, e} := by
  obtain ⟨R, h1, h5, hl⟩ := six_chain_lift1 hb hbc hcd hde hlc hw
  exact landed6_of_clear (pos5 hb hbc hcd hde) (by simp) h1 h5 hl

theorem six_chain_lift2_landed {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hw : 1 / d + 2 / e ≤ 1 / (5 * c)) : Landed6 {1, b, c, d, e} := by
  obtain ⟨R, h1, h5, hl⟩ := six_chain_lift2 hb hbc hcd hde hw
  exact landed6_of_clear (pos5 hb hbc hcd hde) (by simp) h1 h5 hl

end LRC.SpecN.OrderSixChain
