import LonelyRunner.LRC.Spec.ResidueVacancyN

set_option linter.style.longLine false

/-!
# One runner off its GRID slot: slot exit and the next anchor (E1090)

Readings at threshold `1/n`.  A slow reading `δ > 0` (the off runner's lead over the neighbour whose
radius it shares) blocks until `T* = 1/(n δ)`, the instant the lead is one slot.

* `slot_exit` — the off runner's own readings `δ` and `k + δ` (`k ∈ K`): reading `δ` blocks on
  `(0, T*)` and is clear at `T*`; at `T*` every `k + δ` is clear iff `fract (k T*) ≤ 1 − 2/n`.
* `six_slot_exit` — order six, arrangement `1, 2, 3, 4, 5, 5 + 1/m`, subject `5 + 1/m`: lonely at
  `m/6` and at no earlier positive instant iff `m mod 6 ≠ 5`; for `m mod 6 = 5` the reading `1 + 1/m`
  sits on the subject's site at `m/6`.
* `core_periodic` — integer readings repeat every unit of time (the minor return).
* `neighbour_anchor` — the neighbour's readings `δ` and an integer core `C` with no reading divisible
  by `n`, `δ ≤ 1 − 2/n`: the first core-clear instant `t₁ ≥ T*` is the first lonely instant.
* `least_core_clear`, `neighbour_lands`, `six_neighbour_lands` — the least core-clear instant
  `t₁ ≥ T*` exists (and `t₁ < T* + 1`), so the neighbour's rule holds with no hypothesis on `t₁`.
* `neighbour_six_thirty` — order six, `δ = 1/30`, core `{1, 2, 3, 4}`: lonely at `31/6`, not before.

No `sorry`, no `native_decide`, no new axioms.
-/


namespace LRC.SpecN.SlotExit

open LRC.SpecN.ArrangementGrid

theorem clear_iff (n : ℕ) (x : ℝ) :
    (n : ℝ)⁻¹ ≤ circDist x ↔ (n : ℝ)⁻¹ ≤ Int.fract x ∧ Int.fract x ≤ 1 - (n : ℝ)⁻¹ := by
  unfold circDist
  constructor
  · intro h
    exact ⟨le_trans h (min_le_left _ _), by linarith [min_le_right (Int.fract x) (1 - Int.fract x)]⟩
  · rintro ⟨h1, h2⟩
    exact le_min h1 (by linarith)

theorem fract_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : Int.fract y = y :=
  Int.fract_eq_self.mpr ⟨h0, h1⟩

/-- Clear one slot past `x` iff the fractional part of `x` leaves room for the slot. -/
theorem shift_clear_iff {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (n : ℝ)⁻¹ ≤ circDist (x + (n : ℝ)⁻¹) ↔ Int.fract x ≤ 1 - 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnh : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  have h2n : (2 : ℝ) / n = 2 * (n : ℝ)⁻¹ := by ring
  set f := Int.fract x with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hx : x + (n : ℝ)⁻¹ = (f + (n : ℝ)⁻¹) + ((⌊x⌋ : ℤ) : ℝ) := by
    rw [hf, Int.fract]; ring
  rw [hx, circDist_add_int_ag, h2n]
  by_cases hlt : f + (n : ℝ)⁻¹ < 1
  · rw [clear_iff, fract_of_mem (by positivity) hlt]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  · push_neg at hlt
    have e : f + (n : ℝ)⁻¹ = (f + (n : ℝ)⁻¹ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [e, circDist_add_int_ag, clear_iff, fract_of_mem (by linarith) (by linarith)]
    constructor
    · rintro ⟨h, _⟩; linarith
    · intro h; linarith

/-- **Slot exit.**  The slow reading `δ` blocks until `T* = 1/(nδ)` and is clear there; at `T*`
the readings `k + δ` are all clear iff each `fract (k T*) ≤ 1 − 2/n`. -/
theorem slot_exit {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (K : Finset ℕ) :
    (∀ s : ℝ, 0 < s → s < 1 / (n * δ) → circDist (δ * s) < (n : ℝ)⁻¹) ∧
      (n : ℝ)⁻¹ ≤ circDist (δ * (1 / (n * δ))) ∧
      ((∀ k ∈ K, (n : ℝ)⁻¹ ≤ circDist (((k : ℝ) + δ) * (1 / (n * δ)))) ↔
        ∀ k ∈ K, Int.fract ((k : ℝ) * (1 / (n * δ))) ≤ 1 - 2 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnh : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  have hdT : δ * (1 / (n * δ)) = (n : ℝ)⁻¹ := by field_simp
  refine ⟨fun s hs hsT => ?_, ?_, ?_⟩
  · have hds : δ * s < (n : ℝ)⁻¹ := by
      calc δ * s < δ * (1 / (n * δ)) := mul_lt_mul_of_pos_left hsT hδ
        _ = _ := hdT
    unfold circDist
    rw [fract_of_mem (by positivity) (by linarith)]
    exact lt_of_le_of_lt (min_le_left _ _) hds
  · rw [hdT, clear_iff, fract_of_mem (by positivity) (by linarith)]
    exact ⟨le_refl _, by linarith⟩
  · refine forall₂_congr fun k _ => ?_
    have e : ((k : ℝ) + δ) * (1 / (n * δ)) = (k : ℝ) * (1 / (n * δ)) + (n : ℝ)⁻¹ := by
      rw [add_mul, hdT]
    rw [e, shift_clear_iff hn]

theorem fract_nat_div {n : ℕ} (hn : 0 < n) (a : ℕ) :
    Int.fract ((a : ℝ) / n) = ((a % n : ℕ) : ℝ) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, ⟨(a / n : ℕ), ?_⟩⟩
  · rw [div_lt_one hn0]; exact_mod_cast Nat.mod_lt a hn
  · have h := Nat.div_add_mod a n
    have hR : (a : ℝ) = n * ((a / n : ℕ) : ℝ) + ((a % n : ℕ) : ℝ) := by exact_mod_cast h.symm
    rw [Int.cast_natCast, hR]; field_simp; ring

theorem fract_six_iff (k m : ℕ) :
    Int.fract ((k : ℝ) * (m / 6)) ≤ 1 - 2 / ((6 : ℕ) : ℝ) ↔ (k * m) % 6 ≠ 5 := by
  have e : (k : ℝ) * (m / 6) = ((k * m : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by push_cast; ring
  rw [e, fract_nat_div (by norm_num)]
  have hr : (k * m) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h1 : (((k * m % 6 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) ≤ 1 - 2 / ((6 : ℕ) : ℝ)) ↔ ((k * m % 6 : ℕ) : ℝ) ≤ 4 := by
    push_cast; constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h; have : k * m % 6 ≤ 4 := by exact_mod_cast h
    omega
  · intro h; have : k * m % 6 ≤ 4 := by omega
    exact_mod_cast this

/-- **Order six, `1, 2, 3, 4, 5, 5 + 1/m`, subject `5 + 1/m`** (readings `1/m` and `k + 1/m`,
`k = 1, …, 4`).  Reading `1/m` blocks on `(0, m/6)` and is clear at `m/6`; at `m/6` the other four
are all clear iff `m mod 6 ≠ 5`; when `m mod 6 = 5` the reading `1 + 1/m` is on the subject's site. -/
theorem six_slot_exit {m : ℕ} (hm : 1 ≤ m) :
    (∀ s : ℝ, 0 < s → s < m / 6 → circDist ((1 / m : ℝ) * s) < ((6 : ℕ) : ℝ)⁻¹) ∧
      ((6 : ℕ) : ℝ)⁻¹ ≤ circDist ((1 / m : ℝ) * (m / 6)) ∧
      ((∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist (((k : ℝ) + 1 / m) * (m / 6))) ↔
        m % 6 ≠ 5) ∧
      (m % 6 = 5 → circDist ((1 + 1 / (m : ℝ)) * (m / 6)) = 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hδ : (0 : ℝ) < 1 / m := by positivity
  have hT : (1 : ℝ) / ((6 : ℕ) * (1 / m)) = m / 6 := by field_simp; norm_num
  obtain ⟨hblk, hclr, hiff⟩ := slot_exit (n := 6) (by norm_num) hδ ({1, 2, 3, 4} : Finset ℕ)
  rw [hT] at hblk hclr hiff
  refine ⟨hblk, hclr, ?_, ?_⟩
  · rw [hiff]
    simp only [fract_six_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    omega
  · intro h5
    obtain ⟨q, hq⟩ : 6 ∣ m + 1 := by omega
    have e : (1 + 1 / (m : ℝ)) * (m / 6) = (0 : ℝ) + ((q : ℤ) : ℝ) := by
      have hqR : (m : ℝ) + 1 = 6 * q := by exact_mod_cast hq
      push_cast; field_simp; linarith
    rw [e, circDist_add_int_ag]
    unfold circDist; simp

/-- Integer readings repeat every unit of time: the minor return. -/
theorem core_periodic (c : ℕ) (s : ℝ) : circDist ((c : ℝ) * (s + 1)) = circDist ((c : ℝ) * s) := by
  have e : (c : ℝ) * (s + 1) = (c : ℝ) * s + ((c : ℤ) : ℝ) := by push_cast; ring
  rw [e, circDist_add_int_ag]

/-- An integer reading not divisible by `n` is clear at every GRID instant `L + 1/n`. -/
theorem core_clear_grid {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (hc : c % n ≠ 0) (L : ℤ) :
    (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * (L + (n : ℝ)⁻¹)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (c : ℝ) * (L + (n : ℝ)⁻¹) = (c : ℝ) / n + ((c * L : ℤ) : ℝ) := by push_cast; ring
  rw [e, circDist_add_int_ag, clear_iff, fract_nat_div (by omega)]
  have hr1 : 1 ≤ c % n := Nat.pos_of_ne_zero hc
  have hr2 : c % n + 1 ≤ n := Nat.mod_lt _ (by omega)
  have hR1 : (1 : ℝ) ≤ ((c % n : ℕ) : ℝ) := by exact_mod_cast hr1
  have hR2 : ((c % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hr2
  constructor
  · rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hR1 hn0.le
  · rw [div_le_iff₀ hn0, sub_mul, inv_mul_cancel₀ hn0.ne']; linarith

/-- **The neighbour lands at the next anchor.**  Readings `δ` and an integer core `C` with no
reading divisible by `n`, and `δ ≤ 1 − 2/n`.  If `t₁ ≥ T* = 1/(nδ)` is clear for the core and no
instant of `[T*, t₁)` is, then `t₁` is lonely for `δ` and the core, and no earlier positive instant is. -/
theorem neighbour_anchor {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 - 2 / n)
    (C : Finset ℕ) (hC : ∀ c ∈ C, c % n ≠ 0) {t₁ : ℝ} (ht : 1 / (n * δ) ≤ t₁)
    (hcore : ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * t₁))
    (hmin : ∀ s : ℝ, 1 / (n * δ) ≤ s → s < t₁ → ∃ c ∈ C, circDist ((c : ℝ) * s) < (n : ℝ)⁻¹) :
    (n : ℝ)⁻¹ ≤ circDist (δ * t₁) ∧ (∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * t₁)) ∧
      ∀ s : ℝ, 0 < s → s < t₁ →
        circDist (δ * s) < (n : ℝ)⁻¹ ∨ ∃ c ∈ C, circDist ((c : ℝ) * s) < (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdT : δ * (1 / (n * δ)) = (n : ℝ)⁻¹ := by field_simp
  set T := 1 / (n * δ) with hTdef
  set L : ℤ := ⌈T - (n : ℝ)⁻¹⌉ with hL
  have hL1 : T - (n : ℝ)⁻¹ ≤ L := Int.le_ceil _
  have hL2 : (L : ℝ) < T - (n : ℝ)⁻¹ + 1 := Int.ceil_lt_add_one _
  have ht1 : t₁ ≤ L + (n : ℝ)⁻¹ := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc, hb⟩ := hmin (L + (n : ℝ)⁻¹) (by linarith) h
    have := core_clear_grid hn c (hC c hc) L
    linarith
  have h2n : (2 : ℝ) / n = 2 * (n : ℝ)⁻¹ := by ring
  have hlo : (n : ℝ)⁻¹ ≤ δ * t₁ := by rw [← hdT]; exact mul_le_mul_of_nonneg_left ht hδ.le
  have hhi : δ * t₁ ≤ 1 - (n : ℝ)⁻¹ := by
    have : δ * t₁ ≤ δ * (T + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [mul_add, hdT, mul_one] at this
    rw [h2n] at hδ1; linarith
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  refine ⟨?_, hcore, fun s hs hst => ?_⟩
  · rw [clear_iff, fract_of_mem (by linarith) (by linarith)]
    exact ⟨hlo, hhi⟩
  · by_cases hsT : s < T
    · exact Or.inl ((slot_exit hn hδ ∅).1 s hs hsT)
    · push_neg at hsT
      exact Or.inr (hmin s hsT hst)

/-- **Order six, `δ = 1/30`, core `{1, 2, 3, 4}`:** lonely at `31/6 = 5 + 1/6`, the first GRID
anchor after `T* = 5`, and at no earlier positive instant. -/
theorem neighbour_six_thirty :
    ((6 : ℕ) : ℝ)⁻¹ ≤ circDist ((1 / 30 : ℝ) * (31 / 6)) ∧
      (∀ c ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist ((c : ℝ) * (31 / 6))) ∧
      ∀ s : ℝ, 0 < s → s < 31 / 6 →
        circDist ((1 / 30 : ℝ) * s) < ((6 : ℕ) : ℝ)⁻¹ ∨
          ∃ c ∈ ({1, 2, 3, 4} : Finset ℕ), circDist ((c : ℝ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
  have hC : ∀ c ∈ ({1, 2, 3, 4} : Finset ℕ), c % 6 ≠ 0 := by decide
  have ht : (31 / 6 : ℝ) = ((5 : ℤ) : ℝ) + ((6 : ℕ) : ℝ)⁻¹ := by norm_num
  have hcore : ∀ c ∈ ({1, 2, 3, 4} : Finset ℕ), ((6 : ℕ) : ℝ)⁻¹ ≤ circDist ((c : ℝ) * (31 / 6)) := by
    intro c hc; rw [ht]; exact core_clear_grid (by norm_num) c (hC c hc) 5
  have hT : (1 : ℝ) / ((6 : ℕ) * (1 / 30)) = 5 := by norm_num
  have hmin : ∀ s : ℝ, 1 / ((6 : ℕ) * (1 / 30 : ℝ)) ≤ s → s < 31 / 6 →
      ∃ c ∈ ({1, 2, 3, 4} : Finset ℕ), circDist ((c : ℝ) * s) < ((6 : ℕ) : ℝ)⁻¹ := by
    intro s hs hs2
    rw [hT] at hs
    refine ⟨1, by simp, ?_⟩
    have e : ((1 : ℕ) : ℝ) * s = (s - 5) + ((5 : ℤ) : ℝ) := by push_cast; ring
    rw [e, circDist_add_int_ag]
    unfold circDist
    rw [fract_of_mem (by linarith) (by linarith)]
    exact lt_of_le_of_lt (min_le_left _ _) (by push_cast; linarith)
  obtain ⟨h1, -, h2⟩ := neighbour_anchor (n := 6) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 30)
    (by norm_num) _ hC (by rw [hT]; norm_num) hcore hmin
  exact ⟨h1, hcore, h2⟩

/-- **The least anchor exists.**  For a finite integer core with no reading divisible by `n` and any
`T`, there is a least instant `t₁ ≥ T` at which the core is clear, and `t₁ < T + 1`. -/
theorem least_core_clear {n : ℕ} (hn : 2 ≤ n) (C : Finset ℕ) (hC : ∀ c ∈ C, c % n ≠ 0) (T : ℝ) :
    ∃ t₁ : ℝ, T ≤ t₁ ∧ t₁ < T + 1 ∧ (∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * t₁)) ∧
      ∀ s : ℝ, T ≤ s → s < t₁ → ∃ c ∈ C, circDist ((c : ℝ) * s) < (n : ℝ)⁻¹ := by
  set L : ℤ := ⌈T - (n : ℝ)⁻¹⌉ with hL
  have hL1 : T - (n : ℝ)⁻¹ ≤ L := Int.le_ceil _
  have hL2 : (L : ℝ) < T - (n : ℝ)⁻¹ + 1 := Int.ceil_lt_add_one _
  set s₀ : ℝ := L + (n : ℝ)⁻¹ with hs₀
  have hs₀clr : ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s₀) := fun c hc =>
    core_clear_grid hn c (hC c hc) L
  set S : Set ℝ := {s | T ≤ s ∧ s ≤ s₀ ∧ ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s)} with hS
  have hne : S.Nonempty := ⟨s₀, by linarith, le_refl _, hs₀clr⟩
  have hbdd : BddBelow S := ⟨T, fun s hs => hs.1⟩
  have hclosed : IsClosed S := by
    have h1 : IsClosed {s : ℝ | T ≤ s} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {s : ℝ | s ≤ s₀} := isClosed_le continuous_id continuous_const
    have h3 : IsClosed {s : ℝ | ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s)} := by
      have : {s : ℝ | ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s)} =
          ⋂ c ∈ C, {s : ℝ | (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s)} := by
        ext s; simp
      rw [this]
      exact isClosed_biInter fun c _ =>
        isClosed_le continuous_const (circDist_continuous.comp (continuous_const.mul continuous_id))
    have : S = {s : ℝ | T ≤ s} ∩ ({s : ℝ | s ≤ s₀} ∩ {s : ℝ | ∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * s)}) := by
      ext s; simp [hS]
    rw [this]; exact h1.inter (h2.inter h3)
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  refine ⟨sInf S, hmem.1, by linarith [hmem.2.1], hmem.2.2, fun s hs hst => ?_⟩
  by_contra hno
  push_neg at hno
  have : s ∈ S := ⟨hs, by linarith [hmem.2.1], hno⟩
  exact absurd (csInf_le hbdd this) (not_le.mpr hst)

/-- **The neighbour lands at the least anchor, unconditionally.**  Readings `δ` (`0 < δ ≤ 1 − 2/n`)
and a finite integer core with no reading divisible by `n`: some `t₁ ∈ [T*, T* + 1)` is lonely for
`δ` and the core, it is the least core-clear instant at or after `T*`, and no earlier positive
instant is lonely. -/
theorem neighbour_lands {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 - 2 / n)
    (C : Finset ℕ) (hC : ∀ c ∈ C, c % n ≠ 0) :
    ∃ t₁ : ℝ, 1 / (n * δ) ≤ t₁ ∧ t₁ < 1 / (n * δ) + 1 ∧
      (∀ s : ℝ, 1 / (n * δ) ≤ s → s < t₁ → ∃ c ∈ C, circDist ((c : ℝ) * s) < (n : ℝ)⁻¹) ∧
      (n : ℝ)⁻¹ ≤ circDist (δ * t₁) ∧ (∀ c ∈ C, (n : ℝ)⁻¹ ≤ circDist ((c : ℝ) * t₁)) ∧
      ∀ s : ℝ, 0 < s → s < t₁ →
        circDist (δ * s) < (n : ℝ)⁻¹ ∨ ∃ c ∈ C, circDist ((c : ℝ) * s) < (n : ℝ)⁻¹ := by
  obtain ⟨t₁, hT, hT1, hcore, hmin⟩ := least_core_clear hn C hC (1 / (n * δ))
  exact ⟨t₁, hT, hT1, hmin, neighbour_anchor hn hδ hδ1 C hC hT hcore hmin⟩

/-- **Order six, the neighbour `5` in `1, 2, 3, 4, 5, 5 + δ`** (readings `δ, 1, 2, 3, 4`),
`0 < δ ≤ 2/3`: lonely at the least instant `t₁ ∈ [1/(6δ), 1/(6δ) + 1)` at which `1, 2, 3, 4` are
clear, and at no earlier positive instant. -/
theorem six_neighbour_lands {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 2 / 3) :
    ∃ t₁ : ℝ, 1 / (6 * δ) ≤ t₁ ∧ t₁ < 1 / (6 * δ) + 1 ∧
      (6 : ℝ)⁻¹ ≤ circDist (δ * t₁) ∧
      (∀ c ∈ ({1, 2, 3, 4} : Finset ℕ), (6 : ℝ)⁻¹ ≤ circDist ((c : ℝ) * t₁)) ∧
      ∀ s : ℝ, 0 < s → s < t₁ →
        circDist (δ * s) < (6 : ℝ)⁻¹ ∨
          ∃ c ∈ ({1, 2, 3, 4} : Finset ℕ), circDist ((c : ℝ) * s) < (6 : ℝ)⁻¹ := by
  obtain ⟨t₁, h1, h2, -, h3, h4, h5⟩ := neighbour_lands (n := 6) (by norm_num) hδ
    (by norm_num; linarith) ({1, 2, 3, 4} : Finset ℕ) (by decide)
  push_cast at h1 h2 h3 h4 h5
  exact ⟨t₁, h1, h2, h3, h4, h5⟩

end LRC.SpecN.SlotExit
