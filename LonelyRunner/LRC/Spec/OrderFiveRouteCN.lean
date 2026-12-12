import LonelyRunner.LRC.Spec.OrderFiveActLowN
import LonelyRunner.LRC.Spec.OrderFiveActMidN
import LonelyRunner.LRC.Spec.OrderFiveAct13N
import LonelyRunner.LRC.Spec.OrderFiveAct20N
import LonelyRunner.LRC.Spec.OrderFiveAct30N
import LonelyRunner.LRC.Spec.OrderFiveActWidthN
import LonelyRunner.LRC.Spec.DoorsN

/-!
# Order five, route C: the cascade's landing, by actual moves on the compact residual

2026-12-13.  Log E1065; plan `docs/n8/lower/ORDER5_ROUTE_C_v1.md`.

`Landed ds` — the cascade from `t = 1/5` (`R = 1`) reaches a fixed point below `t = 4/5`, lonely
there, and no positive instant before it is lonely (the first lonely time).

* `landed_sorted` — `Landed {1, b, c, d}` for every real `1 ≤ b ≤ c ≤ d`.  Dispatch, on the input
  speeds only:
  - `40 ≤ b`: `high_speed` (`c ≤ 2b`) or `separated`;
  - `2b ≤ c` with `8/3 ≤ b` or `12 ≤ c`: `separated`;
  - `d ≥ 2c` otherwise: a pair cell of length `≥ 1/c ≥ 2/d` (width trees `widthWB`, `widthWA`);
  - `d ≤ 2c`, `b < 8/3`, `2b ≤ c < 12`: the actual-cascade tree `treeB`;
  - `d ≤ 2c`, `b ≤ c ≤ 2b`, `b ≤ 4`: the actual-cascade tree `treeL`;
  - `d ≤ 2c`, `4 ≤ b ≤ 40`: `middle` if `(c − b)(b + 5) ≤ b` or `3b ≤ (c − b)(3b − 10)`; otherwise
    the band lemmas place `(1/b, 1/c)` in a polygon and the actual-cascade trees `treeN4_8`,
    `treeN8_13`, `treeN13_20`, `treeN20_30`, `treeN30_40` follow the cascade move by move.
  The analytic and width branches give a clear instant in `[1, 4)`; the landing follows from
  `first_window_landing`.  The tree branches compute the landing itself (`Lands`).
* `landed3`, `cascade_landed` — any order; any finite set of readings `≥ 1` with `1`, at most four.
* `existenceAtN_five_C`, `lonelyRunnerAtN_five_C` — the order-five statement through this route.

The route does not use the witness trees `certA`, `certB` or `first_window_sorted` of route B, nor
`existenceAtN_five`, `existenceAtN_four`, `five_first_isolation` or `target_forms_agree`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveActual

open ConstructionN MomentIterationN OrderFiveWindow OrderFiveFirstWindow OrderFiveCells

/-- The cascade from `R = 1` lands below `R = 4`, at the first lonely time. -/
def Landed (ds : Finset ℝ) : Prop :=
  ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5) ∧
    Lonely 5 ds ((move 5 ds)^[N] (1 / 5)) ∧ (move 5 ds)^[N] (1 / 5) < 4 / 5 ∧
    ∀ s, 0 < s → Lonely 5 ds s → (move 5 ds)^[N] (1 / 5) ≤ s

theorem landed_of_fixed {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) (h1 : (1 : ℝ) ∈ ds) (N : ℕ)
    (hfix : move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5))
    (hlt : (move 5 ds)^[N] (1 / 5) < 4 / 5) : Landed ds := by
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_lt_of_le one_pos (hge d hd)
  have e : (1 : ℝ) / ((5 : ℕ) * 1) = 1 / 5 := by norm_num
  have h := first_isolation_of_fixed (n := 5) hpos h1 N (by rw [e]; exact hfix)
  rw [e] at h
  exact ⟨N, hfix, h.1, hlt, h.2⟩

theorem landed_of_clear {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) (h1 : (1 : ℝ) ∈ ds)
    (h : ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 ds (R / 5)) : Landed ds := by
  obtain ⟨R, hR1, hR4, hl⟩ := h
  obtain ⟨N, hfix, _, hlt⟩ := first_window_landing hge hR1 hR4 hl
  exact landed_of_fixed hge h1 N hfix hlt

theorem recip_set' (b c d : ℝ) : S4 b⁻¹ c⁻¹ d⁻¹ = {1, b, c, d} := by
  simp only [S4, inv_inv]

theorem mem_ge {b c d : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∀ x ∈ ({1, b, c, d} : Finset ℝ), 1 ≤ x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> first | exact le_rfl | assumption

theorem one_mem4 (b c d : ℝ) : (1 : ℝ) ∈ ({1, b, c, d} : Finset ℝ) := by simp

theorem landed_of_lands {b c d : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : Lands b⁻¹ c⁻¹ d⁻¹ 1) : Landed {1, b, c, d} := by
  obtain ⟨N, hfix, hlt⟩ := h
  rw [recip_set'] at hfix hlt
  exact landed_of_fixed (mem_ge hb hc hd) (one_mem4 b c d) N hfix hlt

/-- Clearing denominators: `p c + q b ≤ r b c` gives `p/b + q/c ≤ r`. -/
theorem recip_lin {b c p q r : ℝ} (hb : 0 < b) (hc : 0 < c) (h : p * c + q * b ≤ r * (b * c)) :
    p * b⁻¹ + q * c⁻¹ ≤ r := by
  have e : p * b⁻¹ + q * c⁻¹ = (p * c + q * b) / (b * c) := by field_simp
  rw [e, div_le_iff₀ (mul_pos hb hc)]; exact h

/-- `k u ≤ v` gives `k / v ≤ 1 / u`. -/
theorem inv_scale {u v k : ℝ} (hu : 0 < u) (hk : 0 < k) (h : k * u ≤ v) : k * v⁻¹ ≤ u⁻¹ := by
  have hv : 0 < v := by nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hv, inv_mul_eq_div, le_div_iff₀ hu]; linarith

/-- `u ≤ q` gives `1 ≤ q / u`. -/
theorem one_le_div' {u q : ℝ} (hu : 0 < u) (h : u ≤ q) : 1 ≤ q * u⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ hu]; linarith

/-- `q ≤ u` gives `q / u ≤ 1`. -/
theorem div_le_one' {u q : ℝ} (hu : 0 < u) (h : q ≤ u) : q * u⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_iff₀ hu]; linarith

/-! ### The band lemmas: inputs `middle` does not take lie in the tree polygons -/

theorem band4_8 {b c : ℝ} (hb0 : 4 ≤ b) (hb1 : b ≤ 8) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    (-576) * b⁻¹ + (676) * c⁻¹ ≤ 9 ∧ (16) * b⁻¹ + (-70) * c⁻¹ ≤ -3 := by
  have hg1 : b + 4 / 9 ≤ c := by nlinarith
  have hg2 : c ≤ b + 6 := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - 16 / 3)]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]

theorem band8_13 {b c : ℝ} (hb0 : 8 ≤ b) (hb1 : b ≤ 13) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    (-913952) * b⁻¹ + (1031048) * c⁻¹ ≤ 5733 ∧ (1274) * b⁻¹ + (-1751) * c⁻¹ ≤ -21 := by
  have hg1 : b + 8 / 13 ≤ c := by nlinarith
  have hg2 : c ≤ b + 12 / 7 := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - 208 / 21)]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]

theorem band13_20 {b c : ℝ} (hb0 : 13 ≤ b) (hb1 : b ≤ 20) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    (-748800) * b⁻¹ + (819013) * c⁻¹ ≤ 2178 ∧ (16820) * b⁻¹ + (-19808) * c⁻¹ ≤ -87 := by
  have hg1 : b + 13 / 18 ≤ c := by nlinarith
  have hg2 : c ≤ b + 39 / 29 := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - 520 / 33)]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]

theorem band20_30 {b c : ℝ} (hb0 : 20 ≤ b) (hb1 : b ≤ 30) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    (-3600) * b⁻¹ + (3844) * c⁻¹ ≤ 5 ∧ (2500) * b⁻¹ + (-2756) * c⁻¹ ≤ -5 := by
  have hg1 : b + 4 / 5 ≤ c := by nlinarith
  have hg2 : c ≤ b + 6 / 5 := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - 24)]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]

theorem band30_40 {b c : ℝ} (hb0 : 30 ≤ b) (hb1 : b ≤ 40) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    (-9600) * b⁻¹ + (10086) * c⁻¹ ≤ 7 ∧ (25600) * b⁻¹ + (-27307) * c⁻¹ ≤ -24 := by
  have hg1 : b + 6 / 7 ≤ c := by nlinarith
  have hg2 : c ≤ b + 9 / 8 := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - 240 / 7)]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]

/-! ### Dispatch on the input speeds -/

/-- **Route C, sorted readings.**  For real `1 ≤ b ≤ c ≤ d` the cascade from `R = 1` lands below
`R = 4` at the first lonely time. -/
theorem landed_sorted {b c d : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Landed {1, b, c, d} := by
  have hc1 : 1 ≤ c := by linarith
  have hd1 : 1 ≤ d := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hge := mem_ge hb hc1 hd1
  have h1 := one_mem4 b c d
  have hx : 0 < b⁻¹ := inv_pos.mpr hb0
  have hy : 0 < c⁻¹ := inv_pos.mpr hc0
  have hz : 0 < d⁻¹ := inv_pos.mpr hd0
  have x1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have yx : c⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 hbc
  have zy : d⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hcd
  by_cases h40 : 40 ≤ b
  · by_cases hc2 : c ≤ 2 * b
    · exact landed_of_clear hge h1 (high_speed h40 hbc hc2 hcd)
    · exact landed_of_clear hge h1 (separated hb (by linarith) hcd (Or.inl (by linarith)))
  have h40' : 1 ≤ 40 * b⁻¹ := one_le_div' hb0 (by linarith)
  by_cases hsep : 2 * b ≤ c
  · by_cases h : 8 / 3 ≤ b ∨ 12 ≤ c
    · exact landed_of_clear hge h1 (separated hb hsep hcd h)
    simp only [not_or, not_le] at h
    have e1 : 2 * c⁻¹ ≤ b⁻¹ := inv_scale hb0 (by norm_num) hsep
    have e2 : 1 ≤ 8 / 3 * b⁻¹ := one_le_div' hb0 h.1.le
    have e3 : 1 ≤ 12 * c⁻¹ := one_le_div' hc0 h.2.le
    by_cases hd2 : 2 * c ≤ d
    · have e4 : 2 * d⁻¹ ≤ c⁻¹ := inv_scale hc0 (by norm_num) hd2
      have := widthWB b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      simp only [inv_inv] at this
      exact landed_of_clear hge h1 this
    · have e4 : 1 / 2 * c⁻¹ ≤ d⁻¹ := inv_scale hd0 (by norm_num) (by linarith)
      exact landed_of_lands hb hc1 hd1 (treeB b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  have hsep' : 1 / 2 * b⁻¹ ≤ c⁻¹ := inv_scale hc0 (by norm_num) (by linarith)
  by_cases hd2 : 2 * c ≤ d
  · have e4 : 2 * d⁻¹ ≤ c⁻¹ := inv_scale hc0 (by norm_num) hd2
    have := widthWA b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [inv_inv] at this
    exact landed_of_clear hge h1 this
  have e4 : 1 / 2 * c⁻¹ ≤ d⁻¹ := inv_scale hd0 (by norm_num) (by linarith)
  rcases le_total b 4 with h4 | h4
  · have e5 := one_le_div' hb0 h4
    exact landed_of_lands hb hc1 hd1 (treeL b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  by_cases hm : (c - b) * (b + 5) ≤ b ∨ 3 * b ≤ (c - b) * (3 * b - 10)
  · exact landed_of_clear hge h1 (middle h4 hbc (by linarith) hcd hm)
  simp only [not_or, not_le] at hm
  rcases le_total b 8 with g1 | g1
  · have hs := band4_8 h4 g1 hm.1 hm.2
    have e0 := div_le_one' hb0 h4
    have e1 := one_le_div' hb0 g1
    exact landed_of_lands hb hc1 hd1 (treeN4_8 b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  rcases le_total b 13 with g2 | g2
  · have hs := band8_13 g1 g2 hm.1 hm.2
    have e0 := div_le_one' hb0 g1
    have e1 := one_le_div' hb0 g2
    exact landed_of_lands hb hc1 hd1 (treeN8_13 b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  rcases le_total b 20 with g3 | g3
  · have hs := band13_20 g2 g3 hm.1 hm.2
    have e0 := div_le_one' hb0 g2
    have e1 := one_le_div' hb0 g3
    exact landed_of_lands hb hc1 hd1 (treeN13_20 b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  rcases le_total b 30 with g4 | g4
  · have hs := band20_30 g3 g4 hm.1 hm.2
    have e0 := div_le_one' hb0 g3
    have e1 := one_le_div' hb0 g4
    exact landed_of_lands hb hc1 hd1 (treeN20_30 b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
  · have hs := band30_40 g4 (by linarith) hm.1 hm.2
    have e0 := div_le_one' hb0 g4
    have e1 := one_le_div' hb0 (show b ≤ 40 by linarith)
    exact landed_of_lands hb hc1 hd1 (treeN30_40 b⁻¹ c⁻¹ d⁻¹ hx hy hz (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

/-- **Route C, three readings `≥ 1` in any order.** -/
theorem landed3 {b c d : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) : Landed {1, b, c, d} := by
  have key : ∀ p q r : ℝ, 1 ≤ p → p ≤ q → q ≤ r →
      ({1, p, q, r} : Finset ℝ) = {1, b, c, d} → Landed {1, b, c, d} := by
    intro p q r hp hpq hqr he
    rw [← he]; exact landed_sorted hp hpq hqr
  have e : ∀ p q r : ℝ, ({1, p, q, r} : Finset ℝ) = {1, b, c, d} ↔
      ∀ x, x = 1 ∨ x = p ∨ x = q ∨ x = r ↔ x = 1 ∨ x = b ∨ x = c ∨ x = d := by
    intro p q r; simp [Finset.ext_iff]
  rcases le_total b c with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
    rcases le_total b d with h3 | h3
  · exact key b c d hb h1 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key b c d hb h1 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key b d c hb h3 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key d b c hd h3 h1 ((e _ _ _).2 (fun x => by tauto))
  · exact key c b d hc h1 h3 ((e _ _ _).2 (fun x => by tauto))
  · exact key c d b hc h2 h3 ((e _ _ _).2 (fun x => by tauto))
  · exact key d c b hd h2 h1 ((e _ _ _).2 (fun x => by tauto))
  · exact key d c b hd h2 h1 ((e _ _ _).2 (fun x => by tauto))

/-- **Route C, a finite set.**  Readings `≥ 1`, including `1`, at most four: the cascade from
`R = 1` lands below `R = 4` at the first lonely time. -/
theorem cascade_landed {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) (h1 : (1 : ℝ) ∈ ds)
    (hcard : ds.card ≤ 4) : Landed ds := by
  set S := ds.erase 1 with hS
  have hSc : S.toList.length ≤ 3 := by
    rw [Finset.length_toList, hS, Finset.card_erase_of_mem h1]; omega
  have hSge : ∀ x ∈ S, 1 ≤ x := fun x hx => hge x (Finset.mem_of_mem_erase hx)
  have hds : ds = insert 1 S := (Finset.insert_erase h1).symm
  have mem : ∀ x, x ∈ S ↔ x ∈ S.toList := fun x => Finset.mem_toList.symm
  obtain ⟨b, c, d, hb, hc, hd, heq⟩ : ∃ b c d : ℝ, 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
      ∀ x, x ∈ S ∨ x = 1 ↔ x = 1 ∨ x = b ∨ x = c ∨ x = d := by
    match hL : S.toList, hSc with
    | [], _ =>
      exact ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, fun x => by
        rw [mem x, hL]; simp⟩
    | [a], _ =>
      have ha : 1 ≤ a := hSge a ((mem a).2 (by rw [hL]; simp))
      exact ⟨a, a, a, ha, ha, ha, fun x => by rw [mem x, hL]; simp; tauto⟩
    | [a, a'], _ =>
      have ha : 1 ≤ a := hSge a ((mem a).2 (by rw [hL]; simp))
      have ha' : 1 ≤ a' := hSge a' ((mem a').2 (by rw [hL]; simp))
      exact ⟨a, a', a', ha, ha', ha', fun x => by rw [mem x, hL]; simp; tauto⟩
    | [a, a', a''], _ =>
      have ha : 1 ≤ a := hSge a ((mem a).2 (by rw [hL]; simp))
      have ha' : 1 ≤ a' := hSge a' ((mem a').2 (by rw [hL]; simp))
      have ha'' : 1 ≤ a'' := hSge a'' ((mem a'').2 (by rw [hL]; simp))
      exact ⟨a, a', a'', ha, ha', ha'', fun x => by rw [mem x, hL]; simp; tauto⟩
    | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega
  have hset : ds = {1, b, c, d} := by
    rw [hds]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := heq x; tauto
  rw [hset]; exact landed3 hb hc hd

/-- **`ExistenceAtN 5` through route C.** -/
theorem existenceAtN_five_C : ExistenceAtN 5 := by
  intro ds hpos hcard
  rcases Finset.eq_empty_or_nonempty ds with rfl | hne
  · exact ⟨1, by norm_num, fun d hd => by simp at hd⟩
  obtain ⟨m, hm, hmin⟩ := ds.exists_min_image id hne
  have hm0 : 0 < m := hpos m hm
  set T := ds.image (fun d => d / m) with hT
  have hT1 : (1 : ℝ) ∈ T := Finset.mem_image.2 ⟨m, hm, div_self hm0.ne'⟩
  have hTge : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    rw [le_div_iff₀ hm0, one_mul]; exact hmin d hd
  have hTc : T.card ≤ 4 := by
    have : T.card ≤ ds.card := Finset.card_image_le
    simp only [Nat.reduceSub] at hcard; omega
  obtain ⟨N, _, hl, _, _⟩ := cascade_landed hTge hT1 hTc
  set s := (move 5 T)^[N] (1 / 5) with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (iterate_ge T (1 / 5) N)
  refine ⟨s / m, by positivity, fun d hd => ?_⟩
  have := hl (d / m) (Finset.mem_image.2 ⟨d, hd, rfl⟩)
  have e : d / m * s = d * (s / m) := by field_simp
  rwa [e] at this

/-- **The lonely-runner statement at five runners through route C.** -/
theorem lonelyRunnerAtN_five_C : LonelyRunnerAtN 5 :=
  lonelyRunnerAtN_of_existence existenceAtN_five_C

end LRC.SpecN.OrderFiveActual
