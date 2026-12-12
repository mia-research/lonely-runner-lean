import LonelyRunner.LRC.Spec.Doors
import LonelyRunner.LRC.Spec.DyadicScaleN

/-!
# From readings to the subject: `four_high` and `layered` on integer and rational arrangements

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v12.md` §23.

`DyadicScaleN.four_high` and `DyadicScaleN.layered` are statements about a family of nonzero integer
readings.  Here they are read for one subject `k` of an arrangement of eight speeds.

* `lonelyForSubject_of_readings` — integer speeds `w`; if the readings `w i − w k` (`i ≠ k`) are all
  at least `1/8` from the integers at some `θ > 0`, the subject is lonely (`LonelyForSubject`).
* `lonelyForSubject_of_scale` — real speeds `v i = c · w i`, `c > 0`: the subject of `w` lonely ⇒ the
  subject of `v` lonely (time `θ / c`).
* `exists_int_scale` — every rational arrangement is `c · w` with `c > 0` and integer `w`; `w` is
  injective when the arrangement is (`exists_int_scale_injective`).
* `four_high_subject`, `layered_subject` — the two theorems for subject `k` of any arrangement
  `v = c · w`, `c > 0`, `w` integer and injective, the valuation hypotheses on the readings `w i − w k`.
* `four_high_arrives`, `layered_arrives` — the same arrangements: the cascade from the bound reaches
  a fixed point (`DoorArrives`, via `doorArrives_iff`).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.DyadicSubject

open LRC.Spec Arrangement LRC.SpecN.DyadicScale

theorem lonelyForSubject_of_readings (w : Fin 8 → ℤ) (k : Fin 8)
    (h : ∃ θ : ℝ, 0 < θ ∧ ∀ i : Fin 8, i ≠ k →
      (8 : ℝ)⁻¹ ≤ circDist (((w i - w k : ℤ) : ℝ) * θ)) :
    LonelyForSubject (fun i => (w i : ℝ)) k := by
  obtain ⟨θ, hθ, hl⟩ := h
  refine ⟨θ, hθ, fun i hi => ?_⟩
  rw [sep_eq]
  have := hl i hi
  push_cast at this
  exact this

theorem lonelyForSubject_of_scale (v w : Fin 8 → ℝ) (k : Fin 8) (c : ℝ) (hc : 0 < c)
    (hvw : ∀ i, v i = c * w i) (h : LonelyForSubject w k) : LonelyForSubject v k := by
  obtain ⟨θ, hθ, hl⟩ := h
  refine ⟨θ / c, div_pos hθ hc, fun i hi => ?_⟩
  have := hl i hi
  rw [sep_eq] at this ⊢
  rw [hvw i, hvw k, show (c * w i - c * w k) * (θ / c) = (w i - w k) * θ by field_simp]
  exact this

/-- **Every rational arrangement is a positive multiple of an integer one.** -/
theorem exists_int_scale (v : Fin 8 → ℚ) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : Fin 8 → ℤ, ∀ i, ((v i : ℚ) : ℝ) = c * w i := by
  set q : ℕ := ∏ i, (v i).den with hq
  have hq0 : 0 < q := Finset.prod_pos (fun i _ => (v i).den_pos)
  have hdvd : ∀ i, (v i).den ∣ q := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨1 / (q : ℝ), by positivity, fun i => (v i).num * (q / (v i).den : ℕ), fun i => ?_⟩
  have hd : ((v i).den : ℝ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
  have hqd : ((q / (v i).den : ℕ) : ℝ) = (q : ℝ) / (v i).den := by
    rw [Nat.cast_div (hdvd i) hd]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  show ((v i : ℚ) : ℝ) = 1 / (q : ℝ) * (((v i).num * ((q / (v i).den : ℕ) : ℤ) : ℤ) : ℝ)
  rw [Int.cast_mul, Int.cast_natCast, hqd]
  conv_lhs => rw [← Rat.num_div_den (v i)]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  field_simp

/-- The integer arrangement of an injective rational arrangement is injective. -/
theorem exists_int_scale_injective (v : Fin 8 → ℚ) (hv : Function.Injective v) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : Fin 8 → ℤ, Function.Injective w ∧ ∀ i, ((v i : ℚ) : ℝ) = c * w i := by
  obtain ⟨c, hc, w, hvw⟩ := exists_int_scale v
  refine ⟨c, hc, w, fun i j h => hv ?_, hvw⟩
  have : ((v i : ℚ) : ℝ) = ((v j : ℚ) : ℝ) := by rw [hvw i, hvw j, h]
  exact_mod_cast this

theorem readings_ne_zero {w : Fin 8 → ℤ} (hw : Function.Injective w) {k i : Fin 8} (hi : i ≠ k) :
    w i - w k ≠ 0 := fun h => hi (hw (by linarith))

/-- **`four_high` for one subject.** -/
theorem four_high_subject (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    LonelyForSubject v k := by
  classical
  apply lonelyForSubject_of_scale v (fun i => (w i : ℝ)) k c hc hvw
  apply lonelyForSubject_of_readings
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hlow' : (Finset.univ.filter (fun i : {i : Fin 8 // i ≠ k} => ¬ (2 : ℤ) ^ e ∣ K i)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_) hlow
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      exact ⟨i.2, hi⟩
    · intro i _ j _ h; exact Subtype.ext h
  obtain ⟨θ, hθ, hl⟩ := four_high K (fun i => readings_ne_zero hw i.2) e (fun i => htop i.1 i.2) hlow'
  exact ⟨θ, hθ, fun i hi => hl ⟨i, hi⟩⟩

/-- **`layered` for one subject.** -/
theorem layered_subject (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    LonelyForSubject v k := by
  classical
  apply lonelyForSubject_of_scale v (fun i => (w i : ℝ)) k c hc hvw
  apply lonelyForSubject_of_readings
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hsize' : ∀ i < m, (Finset.univ.filter (fun j : {i : Fin 8 // i ≠ k} =>
      (2 : ℤ) ^ cut (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ cut i ∣ K j)).card ≤ 3 := by
    intro i hi
    refine le_trans (Finset.card_le_card_of_injOn (fun j => j.1) ?_ ?_) (hsize i hi)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact ⟨j.2, hj⟩
    · intro a _ b _ h; exact Subtype.ext h
  obtain ⟨θ, hθ, hl⟩ := layered K (fun i => readings_ne_zero hw i.2) e m cut hc0 hcm hdec
    (fun i => htop i.1 i.2) (fun i h0 h1 j => hgap i h0 h1 j.1 j.2) hsize'
  exact ⟨θ, hθ, fun i hi => hl ⟨i, hi⟩⟩

theorem injective_of_scale {v : Fin 8 → ℝ} {c : ℝ} (hc : 0 < c) {w : Fin 8 → ℤ}
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) : Function.Injective v := by
  intro i j h
  rw [hvw i, hvw j] at h
  exact hw (by exact_mod_cast mul_left_cancel₀ hc.ne' h)

/-- **The cascade arrives** on the `four_high` arrangements. -/
theorem four_high_arrives (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    DoorArrives v k :=
  (doorArrives_iff (injective_of_scale hc hw hvw) k).mpr
    (four_high_subject v c hc w hw hvw k e htop hlow)

/-- **The cascade arrives** on the `layered` arrangements. -/
theorem layered_arrives (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    DoorArrives v k :=
  (doorArrives_iff (injective_of_scale hc hw hvw) k).mpr
    (layered_subject v c hc w hw hvw k e m cut hc0 hcm hdec htop hgap hsize)

end LRC.SpecN.DyadicSubject
