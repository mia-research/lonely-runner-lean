import LonelyRunner.LRC.Spec.OrderFiveCellsN

/-!
# Order five: one actual move of the cascade, in reciprocal coordinates

2026-12-13.  Route C of the order-five first-window theorem (log E1065): the actual cascade
(`MomentIterationN.move`, the largest next opening over every reading in the way) is followed move by
move on speed chambers.  This module holds the per-move lemmas that the generated trees use.

Readings `1, b, c, d` are written `1, x⁻¹, y⁻¹, z⁻¹` (`x = 1/b`, `y = 1/c`, `z = 1/d`), and an instant
is `t = R/5`.  For a reading `w⁻¹`:

* `clr` — if `(5j + 1) w ≤ R ≤ (5j + 4) w`, the reading is not in the way at `R/5`;
* `blk` — if `(5l − 1) w < R < (5l + 1) w`, it is in the way and its next opening is `(5l + 1) w / 5`;
* `step` — given the status of all four readings, with a largest exit `R'`, one move takes `R/5` to
  `R'/5`;
* `fix` — if no reading is in the way, the move fixes `R/5`;
* `Lands`, `lands_of_move`, `lands_of_fixed` — reaching a fixed point below `R = 4` by iterating.

Every hypothesis is linear in `x, y, z, R` once the integers are numerals.  No `sorry`, no
`native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveActual

open ConstructionN MomentIterationN OrderFiveWindow OrderFiveFirstWindow

/-- The four readings in reciprocal coordinates. -/
noncomputable abbrev S4 (x y z : ℝ) : Finset ℝ := {1, x⁻¹, y⁻¹, z⁻¹}

/-- The cascade started at `R/5` reaches a fixed point below `R = 4`. -/
def Lands (x y z R : ℝ) : Prop :=
  ∃ N : ℕ, move 5 (S4 x y z) ((move 5 (S4 x y z))^[N] (R / 5)) = (move 5 (S4 x y z))^[N] (R / 5) ∧
    (move 5 (S4 x y z))^[N] (R / 5) < 4 / 5

theorem lands_of_move {x y z R R' : ℝ} (h : move 5 (S4 x y z) (R / 5) = R' / 5)
    (h' : Lands x y z R') : Lands x y z R := by
  obtain ⟨N, h1, h2⟩ := h'
  refine ⟨N + 1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, h]; exact h1
  · rw [Function.iterate_succ_apply, h]; exact h2

theorem lands_of_fixed {x y z R : ℝ} (h : move 5 (S4 x y z) (R / 5) = R / 5) (hR : R < 4) :
    Lands x y z R :=
  ⟨0, by simpa using h, by simp only [Function.iterate_zero, id]; linarith⟩

/-- Not in the way: a band of the reading `w⁻¹` contains `R`. -/
theorem clr {w R : ℝ} (hw : 0 < w) (j : ℤ) (h1 : (5 * (j : ℝ) + 1) * w ≤ R)
    (h2 : R ≤ (5 * (j : ℝ) + 4) * w) : ¬ inWay 5 w⁻¹ (R / 5) := by
  unfold inWay
  rw [not_lt]
  apply clear_of_band j
  · rw [inv_mul_eq_div, le_div_iff₀ hw]; linarith
  · rw [inv_mul_eq_div, div_le_iff₀ hw]; linarith

/-- In the way, with its next opening. -/
theorem blk {w R : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (5 * (l : ℝ) - 1) * w < R)
    (h2 : R < (5 * (l : ℝ) + 1) * w) :
    inWay 5 w⁻¹ (R / 5) ∧ nextOpening 5 w⁻¹ (R / 5) = (5 * (l : ℝ) + 1) * w / 5 := by
  have hw' : 0 < w⁻¹ := inv_pos.mpr hw
  have e : w⁻¹ * (R / 5) = R / w / 5 := by field_simp
  have hR1 : 5 * (l : ℝ) - 1 < R / w := by rw [lt_div_iff₀ hw]; linarith
  have hR2 : R / w < 5 * (l : ℝ) + 1 := by rw [div_lt_iff₀ hw]; linarith
  have hk : |w⁻¹ * (R / 5) - l| < ((5 : ℕ) : ℝ)⁻¹ := by
    rw [e, h5_eq, abs_lt]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · unfold inWay
    exact lt_of_le_of_lt (circDist_le_abs_sub_int _ l) hk
  · rw [nextOpening_eq (n := 5) hw' hk, h5_eq]
    field_simp

/-- The status of one reading in a move to `R'`: not in the way, or its next opening is at most
`R'/5`. -/
def St (w R R' : ℝ) : Prop := ¬ inWay 5 w⁻¹ (R / 5) ∨ nextOpening 5 w⁻¹ (R / 5) ≤ R' / 5

/-- The reading `w⁻¹` (with `w > 0`) is in the way and sets the move to `R'`. -/
def Hit (w R R' : ℝ) : Prop := 0 < w ∧ inWay 5 w⁻¹ (R / 5) ∧ nextOpening 5 w⁻¹ (R / 5) = R' / 5

theorem st_clr {w R R' : ℝ} (hw : 0 < w) (j : ℤ) (h1 : (5 * (j : ℝ) + 1) * w ≤ R)
    (h2 : R ≤ (5 * (j : ℝ) + 4) * w) : St w R R' :=
  Or.inl (clr hw j h1 h2)

theorem st_blk {w R R' : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (5 * (l : ℝ) - 1) * w < R)
    (h2 : R < (5 * (l : ℝ) + 1) * w) (h3 : (5 * (l : ℝ) + 1) * w ≤ R') : St w R R' := by
  refine Or.inr ?_
  rw [(blk hw l h1 h2).2]; linarith

theorem hit_blk {w R R' : ℝ} (hw : 0 < w) (l : ℤ) (h1 : (5 * (l : ℝ) - 1) * w < R)
    (h2 : R < (5 * (l : ℝ) + 1) * w) (h3 : (5 * (l : ℝ) + 1) * w = R') : Hit w R R' := by
  refine ⟨hw, (blk hw l h1 h2).1, ?_⟩
  rw [(blk hw l h1 h2).2, h3]

theorem st_of_hit {w R R' : ℝ} (h : Hit w R R') : St w R R' := Or.inr h.2.2.le

theorem mem_S4 {x y z d : ℝ} (hd : d ∈ S4 x y z) :
    d = (1 : ℝ)⁻¹ ∨ d = x⁻¹ ∨ d = y⁻¹ ∨ d = z⁻¹ := by
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hd
  rw [inv_one]; exact hd

theorem inv_mem_S4 {x y z w : ℝ} (hw : w = 1 ∨ w = x ∨ w = y ∨ w = z) : w⁻¹ ∈ S4 x y z := by
  simp only [S4, Finset.mem_insert, Finset.mem_singleton]
  rcases hw with rfl | rfl | rfl | rfl <;> simp

open Classical in
theorem ite_le_of_st {w R R' : ℝ} (hRR : R / 5 ≤ R' / 5) (h : St w R R') :
    (if inWay 5 w⁻¹ (R / 5) then nextOpening 5 w⁻¹ (R / 5) else R / 5) ≤ R' / 5 := by
  split_ifs with hw
  · rcases h with h | h
    · exact absurd hw h
    · exact h
  · exact hRR

/-- **One move.**  Each reading is clear or exits by `R'`, and one of them exits exactly at `R'`. -/
theorem step {x y z R R' : ℝ} (s1 : St 1 R R') (sx : St x R R') (sy : St y R R') (sz : St z R R')
    (hit : Hit 1 R R' ∨ Hit x R R' ∨ Hit y R R' ∨ Hit z R R') :
    move 5 (S4 x y z) (R / 5) = R' / 5 := by
  classical
  obtain ⟨w, hwS, hw⟩ : ∃ w, (w = 1 ∨ w = x ∨ w = y ∨ w = z) ∧ Hit w R R' := by
    rcases hit with h | h | h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨x, Or.inr (Or.inl rfl), h⟩
    · exact ⟨y, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inr rfl)), h⟩
  have hRR : R / 5 ≤ R' / 5 := by
    rw [← hw.2.2]; exact (lt_nextOpening (n := 5) (inv_pos.mpr hw.1) hw.2.1).le
  apply le_antisymm
  · unfold move
    rw [Finset.fold_max_le]
    refine ⟨hRR, fun d hd => ?_⟩
    rcases mem_S4 hd with rfl | rfl | rfl | rfl
    · exact ite_le_of_st hRR s1
    · exact ite_le_of_st hRR sx
    · exact ite_le_of_st hRR sy
    · exact ite_le_of_st hRR sz
  · rw [← hw.2.2]
    exact nextOpening_le_move (inv_mem_S4 hwS) hw.2.1

/-- **A fixed point.**  No reading in the way: the move fixes `R/5`. -/
theorem fix {x y z R : ℝ} (c1 : ¬ inWay 5 (1 : ℝ)⁻¹ (R / 5)) (cx : ¬ inWay 5 x⁻¹ (R / 5))
    (cy : ¬ inWay 5 y⁻¹ (R / 5)) (cz : ¬ inWay 5 z⁻¹ (R / 5)) :
    move 5 (S4 x y z) (R / 5) = R / 5 := by
  classical
  apply le_antisymm _ (le_move _ _)
  unfold move
  rw [Finset.fold_max_le]
  refine ⟨le_rfl, fun d hd => ?_⟩
  rcases mem_S4 hd with rfl | rfl | rfl | rfl
  · exact ite_le_of_st le_rfl (Or.inl c1)
  · exact ite_le_of_st le_rfl (Or.inl cx)
  · exact ite_le_of_st le_rfl (Or.inl cy)
  · exact ite_le_of_st le_rfl (Or.inl cz)

end LRC.SpecN.OrderFiveActual
