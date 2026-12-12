import LonelyRunner.LRC.Spec.OrderFiveRouteCN

/-!
# Order six from order five: the lifted interval and the cone `e ≥ 5d`

2026-12-13.  Log E1066; `docs/n8/lower/ORDER6_DISPLACEMENT_v1.md` §5.  The lift is the colleague's note
"Order-six from order five — a lifted interval, the AP obstruction, and open cascade branches" (§2),
formalised here.

Readings `1 ≤ b ≤ c ≤ d ≤ e` in units of the slowest; at order six `R = 6t`, and a reading `q` is clear at
`R` when `6k + 1 ≤ qR ≤ 6k + 5`.

* `band_of_lonely_five` — clearance at order five gives a band `5k + 1 ≤ qR ≤ 5k + 4`.
* `lift_band` — a band at order five at `R₅` becomes a band at order six on the whole interval
  `|R − 6R₅/5| ≤ 1/(5d)`, for every reading `q ≤ d`.
* `exists_clear_before_six` — a closed interval of length `≥ 2/e` holds an `e`-clear instant before its end.
* `six_high_fast` — for real `1 ≤ b ≤ c ≤ d ≤ e` with `5d ≤ e`, some `R ∈ [1, 5)` has `{1, b, c, d, e}`
  lonely at `R/6`.  The order-five premise is `landed_sorted` (route C, E1065), an explicit dependency.
* `six_high_fast_landed` — there the cascade from `t = 1/6` lands below `t = 5/6`, at the first lonely time.

Not covered: `d ≤ e < 5d`.  There the slow window fails (`ORDER6_DISPLACEMENT_v1.md` §1).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderSixLift

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual

instance : Fact (2 ≤ 6) := ⟨by norm_num⟩

theorem h6_eq : ((6 : ℕ) : ℝ)⁻¹ = 1 / 6 := by norm_num

/-- Clearance at threshold `1/n` gives a band around an integer. -/
theorem band_of_circDist {x a : ℝ} (h : a ≤ circDist x) :
    ∃ k : ℤ, (k : ℝ) + a ≤ x ∧ x ≤ k + 1 - a := by
  refine ⟨⌊x⌋, ?_, ?_⟩
  · have := (le_min_iff.mp h).1
    have e : Int.fract x = x - ⌊x⌋ := rfl
    linarith
  · have := (le_min_iff.mp h).2
    have e : Int.fract x = x - ⌊x⌋ := rfl
    linarith

theorem band_of_lonely_five {q R : ℝ} (h : ((5 : ℕ) : ℝ)⁻¹ ≤ circDist (q * (R / 5))) :
    ∃ k : ℤ, 5 * (k : ℝ) + 1 ≤ q * R ∧ q * R ≤ 5 * k + 4 := by
  obtain ⟨k, h1, h2⟩ := band_of_circDist h
  rw [OrderFiveWindow.h5_eq] at h1 h2
  exact ⟨k, by linarith, by linarith⟩

/-- A band at order six gives clearance at `R/6`. -/
theorem clear_six {q R : ℝ} (k : ℤ) (h1 : 6 * (k : ℝ) + 1 ≤ q * R) (h2 : q * R ≤ 6 * k + 5) :
    ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (q * (R / 6)) := by
  have e : q * (R / 6) = (q * R / 6 - k) + (k : ℝ) := by ring
  rw [e]
  apply Flanks.circDist_ge_of_band (n := 6) k
  · rw [h6_eq]; linarith
  · rw [h6_eq]; linarith

/-- **The lift.**  A band of `q` at order five at `R₅` is a band at order six throughout
`|R − 6R₅/5| ≤ 1/(5d)`, when `0 < q ≤ d`. -/
theorem lift_band {q d R₅ R : ℝ} (hq : 0 < q) (hqd : q ≤ d) (k : ℤ)
    (h1 : 5 * (k : ℝ) + 1 ≤ q * R₅) (h2 : q * R₅ ≤ 5 * k + 4)
    (hR : |R - 6 / 5 * R₅| ≤ 1 / (5 * d)) :
    6 * (k : ℝ) + 1 ≤ q * R ∧ q * R ≤ 6 * k + 5 := by
  have hd : 0 < d := lt_of_lt_of_le hq hqd
  have hqδ : q * (1 / (5 * d)) ≤ 1 / 5 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb := abs_le.mp hR
  have hlo : -(1 / 5) ≤ q * (R - 6 / 5 * R₅) := by nlinarith [mul_le_mul_of_nonneg_left hb.1 hq.le]
  have hhi : q * (R - 6 / 5 * R₅) ≤ 1 / 5 := by nlinarith [mul_le_mul_of_nonneg_left hb.2 hq.le]
  constructor <;> nlinarith

/-- **The width lemma at order six.**  If `v − u ≥ 2/e` then some `R ∈ [u, v)` has reading `e` clear. -/
theorem exists_clear_before_six {e u v : ℝ} (he : 0 < e) (hw : 2 / e ≤ v - u) :
    ∃ R, u ≤ R ∧ R < v ∧ ∃ j : ℤ, 6 * (j : ℝ) + 1 ≤ e * R ∧ e * R ≤ 6 * j + 5 := by
  set m : ℤ := ⌈(e * u - 5) / 6⌉ with hm
  have hm1 : (e * u - 5) / 6 ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (e * u - 5) / 6 + 1 := Int.ceil_lt_add_one _
  have hw' : 2 ≤ e * (v - u) := by
    have := mul_le_mul_of_nonneg_left hw he.le
    rwa [mul_div_cancel₀ _ he.ne'] at this
  have hc : e * u ≤ 6 * m + 5 := by linarith
  by_cases hc1 : 6 * (m : ℝ) + 1 ≤ e * u
  · exact ⟨u, le_rfl, by nlinarith, m, hc1, hc⟩
  · refine ⟨(6 * m + 1) / e, ?_, ?_, m, ?_, ?_⟩
    · rw [le_div_iff₀ he]; linarith
    · rw [div_lt_iff₀ he]; nlinarith
    · rw [mul_div_cancel₀ _ he.ne']
    · rw [mul_div_cancel₀ _ he.ne']; linarith

/-- **Order six, the cone `e ≥ 5d`.**  Some `R ∈ [1, 5)` has all five readings clear. -/
theorem six_high_fast {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : 5 * d ≤ e) :
    ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  -- the order-five premise: a lonely instant `t = R₅/5`, `R₅ ∈ [1, 4)`, for `{1, b, c, d}`
  obtain ⟨N, _, hl, hlt, _⟩ := landed_sorted hb hbc hcd
  set t := (move 5 ({1, b, c, d} : Finset ℝ))^[N] (1 / 5) with ht
  have ht1 : 1 / 5 ≤ t := iterate_ge _ _ N
  set R₅ := 5 * t with hR₅
  have hR₅1 : 1 ≤ R₅ := by rw [hR₅]; linarith
  have hR₅4 : R₅ < 4 := by rw [hR₅]; linarith
  have hband : ∀ q ∈ ({1, b, c, d} : Finset ℝ),
      ∃ k : ℤ, 5 * (k : ℝ) + 1 ≤ q * R₅ ∧ q * R₅ ≤ 5 * k + 4 := by
    intro q hq
    apply band_of_lonely_five
    have : R₅ / 5 = t := by rw [hR₅]; ring
    rw [this]; exact hl q hq
  set S := 6 / 5 * R₅ with hS
  set δ := 1 / (5 * d) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 5 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hw : 2 / e ≤ (S + δ) - (S - δ) := by
    have : 2 / e ≤ 2 * δ := by
      rw [hδ, div_le_iff₀ he0]; field_simp; nlinarith
    linarith
  obtain ⟨R, hRu, hRv, j, hj1, hj2⟩ := exists_clear_before_six he0 hw
  have hRS : |R - S| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨R, by linarith, by linarith, ?_⟩
  have hfour : ∀ q ∈ ({1, b, c, d} : Finset ℝ), 0 < q ∧ q ≤ d := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h <;> rw [h] <;> constructor <;> linarith
  have h4 : ∀ q ∈ ({1, b, c, d} : Finset ℝ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (q * (R / 6)) := by
    intro q hq
    obtain ⟨k, k1, k2⟩ := hband q hq
    obtain ⟨hp, hle⟩ := hfour q hq
    obtain ⟨r1, r2⟩ := lift_band hp hle k k1 k2 hRS
    exact clear_six k r1 r2
  intro q hq
  by_cases hqe : q = e
  · rw [hqe]; exact clear_six j hj1 hj2
  · apply h4 q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    tauto

/-- **The cascade's landing in the cone `e ≥ 5d`.**  From `t = 1/6` the cascade reaches a fixed point below
`t = 5/6`, lonely there, and no positive lonely instant precedes it. -/
theorem six_high_fast_landed {b c d e : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : 5 * d ≤ e) :
    ∃ N : ℕ, move 6 {1, b, c, d, e} ((move 6 {1, b, c, d, e})^[N] (1 / 6)) =
        (move 6 {1, b, c, d, e})^[N] (1 / 6) ∧
      Lonely 6 {1, b, c, d, e} ((move 6 {1, b, c, d, e})^[N] (1 / 6)) ∧
      (move 6 {1, b, c, d, e})^[N] (1 / 6) < 5 / 6 ∧
      ∀ s, 0 < s → Lonely 6 {1, b, c, d, e} s → (move 6 {1, b, c, d, e})^[N] (1 / 6) ≤ s := by
  set ds : Finset ℝ := {1, b, c, d, e} with hds
  have hpos : ∀ q ∈ ds, 0 < q := by
    intro q hq
    simp only [hds, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> linarith
  have h1 : (1 : ℝ) ∈ ds := by simp [hds]
  obtain ⟨R, hR1, hR5, hl⟩ := six_high_fast hb hbc hcd hde
  have hcap := iterate_le_of_lonely (n := 6) hpos hl (show 1 / 6 ≤ R / 6 by linarith)
  obtain ⟨N, hfix⟩ := exists_fixed_of_capped (n := 6) hpos (by norm_num : (0 : ℝ) < 1 / 6) hcap
  have e6 : (1 : ℝ) / ((6 : ℕ) * 1) = 1 / 6 := by norm_num
  have hfirst := first_isolation_of_fixed (n := 6) hpos h1 N (by rw [e6]; exact hfix)
  rw [e6] at hfirst
  refine ⟨N, hfix, hfirst.1, ?_, hfirst.2⟩
  have := hfirst.2 (R / 6) (by linarith) hl
  linarith

end LRC.SpecN.OrderSixLift
