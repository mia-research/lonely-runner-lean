import LonelyRunner.LRC.Spec.OrderSixLiftN

/-!
# Order six: one actual move of the cascade, in reciprocal coordinates

2026-12-13.  The order-six counterpart of `OrderFiveActualN` (route C, log E1065), for the order-six
programme (`docs/n8/lower/ORDER6_PLAN_v1.md`).  The actual cascade (`MomentIterationN.move`, the largest
next opening over every reading in the way) is followed move by move on speed chambers.

Readings `1, b, c, d, e` are written `1, x⁻¹, y⁻¹, z⁻¹, u⁻¹` (`x = 1/b`, …, `u = 1/e`), and an instant is
`t = R/6`.  For a reading `w⁻¹`:

* `clr` — if `(6j + 1) w ≤ R ≤ (6j + 5) w`, the reading is not in the way at `R/6`;
* `blk` — if `(6l − 1) w < R < (6l + 1) w`, it is in the way and its next opening is `(6l + 1) w / 6`;
* `step` — given the status of all five readings, with a largest exit `R'`, one move takes `R/6` to
  `R'/6`;
* `fix` — if no reading is in the way, the move fixes `R/6`;
* `Lands`, `lands_of_move`, `lands_of_fixed` — reaching a fixed point below `R = B` by iterating.

Every hypothesis is linear in `x, y, z, u, R` once the integers are numerals.  No `sorry`, no
`native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderSixActual

open ConstructionN MomentIterationN OrderSixLift

/-- The five readings in reciprocal coordinates. -/
noncomputable abbrev S5 (x y z u : ℝ) : Finset ℝ := {1, x⁻¹, y⁻¹, z⁻¹, u⁻¹}

/-- The cascade started at `R/6` reaches a fixed point below `R = B`. -/
def Lands (B x y z u R : ℝ) : Prop :=
  ∃ N : ℕ, move 6 (S5 x y z u) ((move 6 (S5 x y z u))^[N] (R / 6)) = (move 6 (S5 x y z u))^[N] (R / 6) ∧
    (move 6 (S5 x y z u))^[N] (R / 6) < B / 6

theorem lands_of_move {B x y z u R R' : ℝ} (h : move 6 (S5 x y z u) (R / 6) = R' / 6)
    (h' : Lands B x y z u R') : Lands B x y z u R := by
  obtain ⟨N, h1, h2⟩ := h'
  refine ⟨N + 1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, h]; exact h1
  · rw [Function.iterate_succ_apply, h]; exact h2

theorem lands_of_fixed {B x y z u R : ℝ} (h : move 6 (S5 x y z u) (R / 6) = R / 6) (hR : R < B) :
    Lands B x y z u R :=
  ⟨0, by simpa using h, by simp only [Function.iterate_zero, id]; linarith⟩

/-- Not in the way: a band of the reading `w⁻¹` contains `R`. -/
theorem clr {w R : ℝ} (hw : 0 < w) (j : ℤ) (h1 : (6 * (j : ℝ) + 1) * w ≤ R)
    (h2 : R ≤ (6 * (j : ℝ) + 5) * w) : ¬ inWay 6 w⁻¹ (R / 6) := by
  unfold inWay
  rw [not_lt]
  apply clear_six j
  · rw [inv_mul_eq_div, le_div_iff₀ hw]; linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hw]; linarith

/-- In the way, with its next opening. -/
theorem blk {w R : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (6 * (l : ℝ) - 1) * w < R)
    (h2 : R < (6 * (l : ℝ) + 1) * w) :
    inWay 6 w⁻¹ (R / 6) ∧ nextOpening 6 w⁻¹ (R / 6) = (6 * (l : ℝ) + 1) * w / 6 := by
  have hw' : 0 < w⁻¹ := inv_pos.mpr hw
  have e : w⁻¹ * (R / 6) = R / w / 6 := by field_simp
  have hR1 : 6 * (l : ℝ) - 1 < R / w := by rw [lt_div_iff₀ hw]; linarith
  have hR2 : R / w < 6 * (l : ℝ) + 1 := by rw [div_lt_iff₀ hw]; linarith
  have hk : |w⁻¹ * (R / 6) - l| < ((6 : ℕ) : ℝ)⁻¹ := by
    rw [e, h6_eq, abs_lt]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · unfold inWay
    exact lt_of_le_of_lt (circDist_le_abs_sub_int _ l) hk
  · rw [nextOpening_eq (n := 6) hw' hk, h6_eq]
    field_simp

/-- The status of one reading in a move to `R'`: not in the way, or its next opening is at most
`R'/6`. -/
def St (w R R' : ℝ) : Prop := ¬ inWay 6 w⁻¹ (R / 6) ∨ nextOpening 6 w⁻¹ (R / 6) ≤ R' / 6

/-- The reading `w⁻¹` (with `w > 0`) is in the way and sets the move to `R'`. -/
def Hit (w R R' : ℝ) : Prop := 0 < w ∧ inWay 6 w⁻¹ (R / 6) ∧ nextOpening 6 w⁻¹ (R / 6) = R' / 6

theorem st_clr {w R R' : ℝ} (hw : 0 < w) (j : ℤ) (h1 : (6 * (j : ℝ) + 1) * w ≤ R)
    (h2 : R ≤ (6 * (j : ℝ) + 5) * w) : St w R R' :=
  Or.inl (clr hw j h1 h2)

theorem st_blk {w R R' : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (6 * (l : ℝ) - 1) * w < R)
    (h2 : R < (6 * (l : ℝ) + 1) * w) (h3 : (6 * (l : ℝ) + 1) * w ≤ R') : St w R R' := by
  refine Or.inr ?_
  rw [(blk hw l h1 h2).2]; linarith

theorem hit_blk {w R R' : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (6 * (l : ℝ) - 1) * w < R)
    (h2 : R < (6 * (l : ℝ) + 1) * w) (h3 : (6 * (l : ℝ) + 1) * w = R') : Hit w R R' := by
  refine ⟨hw, (blk hw l h1 h2).1, ?_⟩
  rw [(blk hw l h1 h2).2, h3]

theorem st_of_hit {w R R' : ℝ} (h : Hit w R R') : St w R R' := Or.inr h.2.2.le

theorem mem_S5 {x y z u d : ℝ} (hd : d ∈ S5 x y z u) :
    d = (1 : ℝ)⁻¹ ∨ d = x⁻¹ ∨ d = y⁻¹ ∨ d = z⁻¹ ∨ d = u⁻¹ := by
  simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hd
  rw [inv_one]; exact hd

theorem inv_mem_S5 {x y z u w : ℝ} (hw : w = 1 ∨ w = x ∨ w = y ∨ w = z ∨ w = u) : w⁻¹ ∈ S5 x y z u := by
  simp only [S5, Finset.mem_insert, Finset.mem_singleton]
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp

open Classical in
theorem ite_le_of_st {w R R' : ℝ} (hRR : R / 6 ≤ R' / 6) (h : St w R R') :
    (if inWay 6 w⁻¹ (R / 6) then nextOpening 6 w⁻¹ (R / 6) else R / 6) ≤ R' / 6 := by
  split_ifs with hw
  · rcases h with h | h
    · exact absurd hw h
    · exact h
  · exact hRR

/-- **One move.**  Each reading is clear or exits by `R'`, and one of them exits exactly at `R'`. -/
theorem step {x y z u R R' : ℝ} (s1 : St 1 R R') (sx : St x R R') (sy : St y R R') (sz : St z R R')
    (su : St u R R') (hit : Hit 1 R R' ∨ Hit x R R' ∨ Hit y R R' ∨ Hit z R R' ∨ Hit u R R') :
    move 6 (S5 x y z u) (R / 6) = R' / 6 := by
  classical
  obtain ⟨w, hwS, hw⟩ : ∃ w, (w = 1 ∨ w = x ∨ w = y ∨ w = z ∨ w = u) ∧ Hit w R R' := by
    rcases hit with h | h | h | h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨x, Or.inr (Or.inl rfl), h⟩
    · exact ⟨y, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
    · exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inr rfl))), h⟩
  have hRR : R / 6 ≤ R' / 6 := by
    rw [← hw.2.2]; exact (lt_nextOpening (n := 6) (inv_pos.mpr hw.1) hw.2.1).le
  apply le_antisymm
  · unfold move
    rw [Finset.fold_max_le]
    refine ⟨hRR, fun d hd => ?_⟩
    rcases mem_S5 hd with rfl | rfl | rfl | rfl | rfl
    · exact ite_le_of_st hRR s1
    · exact ite_le_of_st hRR sx
    · exact ite_le_of_st hRR sy
    · exact ite_le_of_st hRR sz
    · exact ite_le_of_st hRR su
  · rw [← hw.2.2]
    exact nextOpening_le_move (inv_mem_S5 hwS) hw.2.1

/-- **A fixed point.**  No reading in the way: the move fixes `R/6`. -/
theorem fix {x y z u R : ℝ} (c1 : ¬ inWay 6 (1 : ℝ)⁻¹ (R / 6)) (cx : ¬ inWay 6 x⁻¹ (R / 6))
    (cy : ¬ inWay 6 y⁻¹ (R / 6)) (cz : ¬ inWay 6 z⁻¹ (R / 6)) (cu : ¬ inWay 6 u⁻¹ (R / 6)) :
    move 6 (S5 x y z u) (R / 6) = R / 6 := by
  classical
  apply le_antisymm _ (le_move _ _)
  unfold move
  rw [Finset.fold_max_le]
  refine ⟨le_rfl, fun d hd => ?_⟩
  rcases mem_S5 hd with rfl | rfl | rfl | rfl | rfl
  · exact ite_le_of_st le_rfl (Or.inl c1)
  · exact ite_le_of_st le_rfl (Or.inl cx)
  · exact ite_le_of_st le_rfl (Or.inl cy)
  · exact ite_le_of_st le_rfl (Or.inl cz)
  · exact ite_le_of_st le_rfl (Or.inl cu)

end LRC.SpecN.OrderSixActual
