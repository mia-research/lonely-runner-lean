import LonelyRunner.LRC.Spec.DyadicNbhdN

/-!
# The cascade's landing is capped by the dyadic instant (`four_high`, `layered`)

2026-12-12.  Companion to `DyadicScaleN`, `DyadicSubjectN`, `DyadicNbhdN`.

**The objects.**  For subject `k` of `v : Fin 8 → ℝ` the cascade is the iteration of
`move 8 (diffSet v k)` from `firstReading v k = 1 / (8 · leastDisp v k)` (`Spec/Doors.lean`,
`DoorArrives`).  `first_isolation_of_fixed` (`Cascade/Iteration.lean`) is stated on a difference set
`ds` from the start `1 / (n · m)` with `m ∈ ds`; here `ds = diffSet v k`, `m = leastDisp v k`
(`leastDisp_mem`), `n = 8`, and the start is `firstReading v k` (definitionally `1 / ((8 : ℕ) · m)`).
`lonelyAt_iff_lonely_diffSet` moves between `LonelyAt v k` and `Lonely 8 (diffSet v k)`.

* `LandsBy v k θ` — every iterate of the cascade is `≤ θ`, and some iterate is a fixed point which
  is a positive lonely instant, `≤ θ`, and at or before every positive lonely instant.
* `landsBy_of_lonelyAt` — injective `v`, `θ > 0`, subject lonely at `θ`: `LandsBy v k θ`.
  (Through `bound_le_of_lonely`, `iterate_le_of_lonely`, `exists_fixed_of_lonely`,
  `first_isolation_of_fixed`.)
* `doorCapped_of_landsBy`, `doorArrives_of_landsBy` — `LandsBy` gives door 3 with cap `θ` and door 2.
* `lonelyAt_of_clr` — `v = c · w`, `c > 0`; if every reading `w i − w k` is clear (`Clr e`) at the odd
  numerator `u`, subject `k` of `v` is lonely at `u / (2^(e+3) · c)`.
* `four_high_clr_subject`, `layered_clr_subject` — the clear odd numerator of `four_high_clr` /
  `layered_clr`, read for the subject's readings `w i − w k`.
* `four_high_cap`, `layered_cap` — subject `k` of `v = c · w` (`c > 0`, `w` integer and injective)
  under the family's valuation hypotheses: some odd `u > 0` with every reading clear at `u`, and
  `LandsBy v k (u / (2^(e+3) · c))`.
* `nbhd_lonelyAt_of_strict_readings` — variant of `DyadicNbhd.nbhd_of_strict_readings` that names the
  instant: strict readings at `θ` give `∀ᶠ v' in 𝓝 v, LonelyAt v' k (θ / c)`.
* `four_high_nbhd_cap`, `layered_nbhd_cap` — add "no reading of valuation exactly `e`": one odd
  `u > 0` such that every injective `v'` in a neighbourhood of `v` has `LandsBy v' k (u / (2^(e+3) · c))`.

**Scope.**  Commensurable `v = c · w`, `c > 0`, `w : Fin 8 → ℤ` injective; one subject `k`; the
valuation hypotheses of `four_high` / `layered` on the readings `w i − w k` (plus `hmid`, no reading
of valuation exactly `e`, for the neighbourhood forms).  Nothing about irrational arrangements beyond
the (non-explicit) neighbourhood statements; `DyadicRadiusN` gives an explicit radius.  The landing is
**bounded above, not located**: the fixed point is `≤ u / (2^(e+3) · c)`, and nothing here says which
iterate or which instant it is.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.DyadicCap

open Filter Topology LRC.Spec Arrangement MomentIterationN LRC.SpecN.DyadicScale
open LRC.SpecN.DyadicSubject LRC.SpecN.DyadicNbhd LRC.SpecN.UnitResidueNbhd

/-- **The cascade lands by `θ`.**  Every iterate of the cascade from the subject's first reading is
at most `θ`, and some iterate is a fixed point of the move that is a positive lonely
instant, at most `θ`, and at or before every positive lonely instant (the first isolation). -/
def LandsBy (v : Fin 8 → ℝ) (k : Fin 8) (θ : ℝ) : Prop :=
  (∀ N : ℕ, (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ) ∧
  ∃ N : ℕ, move 8 (diffSet v k) ((move 8 (diffSet v k))^[N] (firstReading v k))
      = (move 8 (diffSet v k))^[N] (firstReading v k) ∧
    0 < (move 8 (diffSet v k))^[N] (firstReading v k) ∧
    LonelyAt v k ((move 8 (diffSet v k))^[N] (firstReading v k)) ∧
    (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ ∧
    ∀ s : ℝ, 0 < s → LonelyAt v k s → (move 8 (diffSet v k))^[N] (firstReading v k) ≤ s

theorem firstReading_eq (v : Fin 8 → ℝ) (k : Fin 8) :
    firstReading v k = 1 / (((8 : ℕ) : ℝ) * leastDisp v k) := by
  unfold firstReading; norm_num

/-- **A lonely instant caps the cascade.**  Injective `v`, subject lonely at `θ > 0`: the cascade
from the first reading never passes `θ`, and its fixed point (the first isolation) is at or before
`θ`. -/
theorem landsBy_of_lonelyAt {v : Fin 8 → ℝ} (hv : Function.Injective v) (k : Fin 8) {θ : ℝ}
    (hθ : 0 < θ) (hl : LonelyAt v k θ) : LandsBy v k θ := by
  have hL : Lonely 8 (diffSet v k) θ := lonelyAt_iff_lonely_diffSet.mp hl
  have hpos := diffSet_pos hv k
  have hm := leastDisp_mem v k
  have hb : 1 / (((8 : ℕ) : ℝ) * leastDisp v k) ≤ θ :=
    bound_le_of_lonely (n := 8) hm (hpos _ hm) hL hθ
  have hall : ∀ N : ℕ, (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ := by
    intro N
    rw [firstReading_eq]
    exact iterate_le_of_lonely (n := 8) hpos hL hb N
  refine ⟨hall, ?_⟩
  obtain ⟨N, hfix⟩ := exists_fixed_of_lonely (n := 8) hpos hm hθ hL
  obtain ⟨hlon, hleast⟩ := first_isolation_of_fixed (n := 8) hpos hm N hfix
  rw [← firstReading_eq] at hfix hlon hleast
  refine ⟨N, hfix, lt_of_lt_of_le (firstReading_pos hv k) (iterate_ge (n := 8) _ _ N),
    lonelyAt_iff_lonely_diffSet.mpr hlon, hall N, fun s hs hls => ?_⟩
  exact hleast s hs (lonelyAt_iff_lonely_diffSet.mp hls)

/-- `LandsBy` is door 3 with the cap named. -/
theorem doorCapped_of_landsBy {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    DoorCapped v k := ⟨θ, h.1⟩

/-- `LandsBy` is door 2. -/
theorem doorArrives_of_landsBy {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    DoorArrives v k := by
  obtain ⟨-, N, hfix, -⟩ := h
  exact ⟨N, hfix⟩

/-- **The dyadic instant is lonely.**  `v = c · w`, `c > 0`; every reading `w i − w k` clear at the
numerator `u` at scale `2^e`: subject `k` of `v` lonely at `u / (2^(e+3) · c)`. -/
theorem lonelyAt_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u) :
    LonelyAt v k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  intro i hi
  rw [sep_eq, hvw i, hvw k]
  have h := circ_of_clr e (hcl i hi)
  have ex : (c * (w i : ℝ) - c * (w k : ℝ)) * ((u : ℝ) / (2 ^ (e + 3) * c))
      = (((w i - w k : ℤ) : ℤ) : ℝ) * ((u : ℝ) / 2 ^ (e + 3)) := by
    push_cast; field_simp
  rw [ex]; exact h

/-- The clear odd numerator of `four_high_clr`, for the subject's readings. -/
theorem four_high_clr_subject (w : Fin 8 → ℤ) (hw : Function.Injective w) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ i, i ≠ k → Clr e (w i - w k) u := by
  classical
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hlow' : (Finset.univ.filter
      (fun i : {i : Fin 8 // i ≠ k} => ¬ (2 : ℤ) ^ e ∣ K i)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_) hlow
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      exact ⟨i.2, hi⟩
    · intro i _ j _ h; exact Subtype.ext h
  obtain ⟨u, hu, hu0, hcl⟩ :=
    four_high_clr K (fun i => readings_ne_zero hw i.2) e (fun i => htop i.1 i.2) hlow'
  exact ⟨u, hu, hu0, fun i hi => hcl ⟨i, hi⟩⟩

/-- The clear odd numerator of `layered_clr`, for the subject's readings. -/
theorem layered_clr_subject (w : Fin 8 → ℤ) (hw : Function.Injective w) (k : Fin 8) (e m : ℕ)
    (cut : ℕ → ℕ) (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ i, i ≠ k → Clr e (w i - w k) u := by
  classical
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hsize' : ∀ i < m, (Finset.univ.filter (fun j : {i : Fin 8 // i ≠ k} =>
      (2 : ℤ) ^ cut (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ cut i ∣ K j)).card ≤ 3 := by
    intro i hi
    refine le_trans (Finset.card_le_card_of_injOn (fun j => j.1) ?_ ?_) (hsize i hi)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact ⟨j.2, hj⟩
    · intro a _ b _ h; exact Subtype.ext h
  obtain ⟨u, hu, hu0, hcl⟩ := layered_clr K (fun i => readings_ne_zero hw i.2) e m cut hc0 hcm hdec
    (fun i => htop i.1 i.2) (fun i h0 h1 j => hgap i h0 h1 j.1 j.2) hsize'
  exact ⟨u, hu, hu0, fun i hi => hcl ⟨i, hi⟩⟩

/-- **`four_high`: the cascade lands by the dyadic instant.** -/
theorem four_high_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      LandsBy v k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  obtain ⟨u, hu, hu0, hcl⟩ := four_high_clr_subject w hw k e htop hlow
  refine ⟨u, hu, hu0, hcl, landsBy_of_lonelyAt (injective_of_scale hc hw hvw) k ?_
    (lonelyAt_of_clr v c hc w hvw k e u hcl)⟩
  have : (0 : ℝ) < u := by exact_mod_cast hu0
  positivity

/-- **`layered`: the cascade lands by the dyadic instant.** -/
theorem layered_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      LandsBy v k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  obtain ⟨u, hu, hu0, hcl⟩ :=
    layered_clr_subject w hw k e m cut hc0 hcm hdec htop hgap hsize
  refine ⟨u, hu, hu0, hcl, landsBy_of_lonelyAt (injective_of_scale hc hw hvw) k ?_
    (lonelyAt_of_clr v c hc w hvw k e u hcl)⟩
  have : (0 : ℝ) < u := by exact_mod_cast hu0
  positivity

/-- **Strict readings at a named instant: a neighbourhood lonely at that instant.**  Variant of
`DyadicNbhd.nbhd_of_strict_readings` that keeps the instant `θ / c`. -/
theorem nbhd_lonelyAt_of_strict_readings (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (θ : ℝ)
    (hs : ∀ i, i ≠ k → (8 : ℝ)⁻¹ < circDist (((w i - w k : ℤ) : ℝ) * θ)) :
    ∀ᶠ v' in 𝓝 v, LonelyAt v' k (θ / c) := by
  let F : (Fin 8 → ℝ) → ({i : Fin 8 // i ≠ k} → ℝ) := fun v' i => v' i.1 - v' k
  have hF : Continuous F :=
    continuous_pi (fun i => (continuous_apply i.1).sub (continuous_apply k))
  have hstrict : ∀ i, ((8 : ℕ) : ℝ)⁻¹ < circDist (F v i * (θ / c)) := by
    intro i
    have e : F v i * (θ / c) = ((w i.1 - w k : ℤ) : ℝ) * θ := by
      simp only [F, hvw]; push_cast; field_simp
    rw [e]
    have := hs i.1 i.2
    push_cast at this ⊢
    exact this
  have hev := lonely_nbhd_of_strict (n := 8) (F v) (θ / c) hstrict
  have hev' := hF.continuousAt.tendsto.eventually hev
  filter_upwards [hev'] with v' hv'
  intro i hi
  rw [sep_eq]
  have := hv' ⟨i, hi⟩
  push_cast at this
  exact this

/-- Strictly clear readings at `u` (odd), clear and of valuation not exactly `e`: a neighbourhood of
`v` in which every injective arrangement lands by `u / (2^(e+3) · c)`. -/
theorem nbhd_landsBy_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  have hev := nbhd_lonelyAt_of_strict_readings v c hc w hvw k ((u : ℝ) / 2 ^ (e + 3))
    (fun i hi => strict_of_clr e hu (hcl i hi) (hmid i hi))
  have hθ : (0 : ℝ) < (u : ℝ) / (2 ^ (e + 3) * c) := by
    have : (0 : ℝ) < u := by exact_mod_cast hu0
    positivity
  filter_upwards [hev] with v' hv' hinj
  rw [div_div] at hv'
  exact landsBy_of_lonelyAt hinj k hθ hv'

/-- **`four_high`: one dyadic cap for a whole neighbourhood.** -/
theorem four_high_nbhd_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧
      ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  obtain ⟨u, hu, hu0, hcl⟩ := four_high_clr_subject w hw k e htop hlow
  exact ⟨u, hu, hu0, nbhd_landsBy_of_clr v c hc w hvw k e u hu hu0 hcl hmid⟩

/-- **`layered`: one dyadic cap for a whole neighbourhood.** -/
theorem layered_nbhd_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧
      ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  obtain ⟨u, hu, hu0, hcl⟩ :=
    layered_clr_subject w hw k e m cut hc0 hcm hdec htop hgap hsize
  exact ⟨u, hu, hu0, nbhd_landsBy_of_clr v c hc w hvw k e u hu hu0 hcl hmid⟩

end LRC.SpecN.DyadicCap

#print axioms LRC.SpecN.DyadicCap.firstReading_eq
#print axioms LRC.SpecN.DyadicCap.landsBy_of_lonelyAt
#print axioms LRC.SpecN.DyadicCap.doorCapped_of_landsBy
#print axioms LRC.SpecN.DyadicCap.doorArrives_of_landsBy
#print axioms LRC.SpecN.DyadicCap.lonelyAt_of_clr
#print axioms LRC.SpecN.DyadicCap.four_high_clr_subject
#print axioms LRC.SpecN.DyadicCap.layered_clr_subject
#print axioms LRC.SpecN.DyadicCap.four_high_cap
#print axioms LRC.SpecN.DyadicCap.layered_cap
#print axioms LRC.SpecN.DyadicCap.nbhd_lonelyAt_of_strict_readings
#print axioms LRC.SpecN.DyadicCap.nbhd_landsBy_of_clr
#print axioms LRC.SpecN.DyadicCap.four_high_nbhd_cap
#print axioms LRC.SpecN.DyadicCap.layered_nbhd_cap
