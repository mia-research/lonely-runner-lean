import Root1EndpointSlowTransferV4

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here: root owns the
compiler. No `sorry`, no new data, no cascade run.

Object: the actual native cascade `step` on the readings of a point of
`Root1Domain` (parent 1: g3 in [4,5]; the paid parent has g3 in [3,4]).
Scaled time R = 8t throughout.

Mechanism. S, E, F are the paid parent's phases verbatim (x3's reading
g3*R stays in [1,7] there for every Root1 point). At A (R = 9/g4) and
G (R = 41/g6) the x3 reading g3*R may lie in (7,9): x3 is then within 1/8
of its first lap and its next opening is R = 9/g3 (call it X). This is the
first-lap exit law that sets E (x5, 9/g5) and A (x4, 9/g4), one reader
lower. At A, x3's opening dominates the only other possible blocker x6
(41*g3 < 9*g6). At X the readers x0..x4 are clear on all of Root1Domain;
x5 and x6 are clear exactly under `XClear`.

Main theorem `root1_cascade_fixes`: on Root1Domain, if the actual word
reaches X then XClear is assumed, and the cascade fixes. Every step is the
native `step`; there is NO use of `exists_fixed_of_lonely`.
-/

namespace N8Review.ClaudeRoot1Dec3Handover

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer

/-! ## Chain adapter (five moves; same pattern as the paid four-move one) -/

theorem r1_seq_succ (ds : Finset ℝ) (t0 : ℝ) (n : ℕ) :
    cascadeSeq ds t0 (n+1) = step ds (cascadeSeq ds t0 n) := by
  unfold cascadeSeq
  rw [Function.iterate_succ_apply']

theorem r1_fixes_after_five_moves {ds : Finset ℝ} {t0 t1 t2 t3 t4 t5 : ℝ}
    (h0 : step ds t0 = t1) (h1 : step ds t1 = t2) (h2 : step ds t2 = t3)
    (h3 : step ds t3 = t4) (h4 : step ds t4 = t5)
    (hfix : step ds t5 = t5) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨5, ?_⟩⟩
  have h1' : cascadeSeq ds t0 1 = t1 := by
    rw [r1_seq_succ]
    simp [cascadeSeq_zero, h0]
  have h2' : cascadeSeq ds t0 2 = t2 := by
    rw [r1_seq_succ, h1']
    exact h1
  have h3' : cascadeSeq ds t0 3 = t3 := by
    rw [r1_seq_succ, h2']
    exact h2
  have h4' : cascadeSeq ds t0 4 = t4 := by
    rw [r1_seq_succ, h3']
    exact h3
  have h5' : cascadeSeq ds t0 5 = t5 := by
    rw [r1_seq_succ, h4']
    exact h4
  calc
    cascadeSeq ds t0 (5+1) = step ds (cascadeSeq ds t0 5) := r1_seq_succ ds t0 5
    _ = step ds t5 := congrArg (step ds) h5'
    _ = t5 := hfix
    _ = cascadeSeq ds t0 5 := h5'.symm

/-! ## S phase, R = 1 (paid `Parent2529Start`, with g3 ≤ 5 ≤ 7) -/

theorem r1_start_clear_except {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hne : i ≠ 5) :
    (1/8 : ℝ) ≤ distInt (g i * (1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  fin_cases i
  · change (1/8 : ℝ) ≤ distInt (g 0 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 1 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 2 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 3 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · change (1/8 : ℝ) ≤ distInt (g 4 * (1/8))
    apply clear_of_window 0 <;> norm_num <;> linarith
  · exact (hne rfl).elim
  · change (1/8 : ℝ) ≤ distInt (g 6 * (1/8))
    apply clear_of_window 3 <;> norm_num <;> linarith

theorem r1_start_move_to_E {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hgt : 7 < g 5) :
    IsMove (readings g) (1/8) (9/g 5/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hphase : |g 5 * (1/8) - (1 : ℤ)| < 1/8 := by
    rw [abs_lt]
    norm_num
    constructor <;> linarith
  have hblocked : InWay (g 5) (1/8) := by
    apply inWay_of_scaled_zone (z := 1)
    · norm_num; linarith
    · norm_num; linarith
  have hopen : nextOpening (g 5) (1/8) = 9/g 5/8 := by
    rw [Fresh.Cascade.nextOpening_eq hphase]
    field_simp <;> ring
  apply parent_move_of_unique_blocker (R := 1) (T := 9/g 5) 5 hblocked ?_ hopen
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases he : i = 5
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (r1_start_clear_except hp i he)) hw).elim

theorem r1_start_step_to_E {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hgt : 7 < g 5) :
    step (readings g) (1/8) = 9/g 5/8 :=
  parent_step_eq_of_move (R := 1) (T := 9/g 5) (r1_start_move_to_E hp hgt)

theorem r1_start_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (heq : g 5 = 7) :
    step (readings g) (1/8) = 1/8 := by
  apply parent_step_eq_of_clear (R := 1)
  intro i
  apply not_lt_of_ge
  by_cases hi : i = 5
  · subst i
    apply clear_of_window 0 <;> rw [heq] <;> norm_num
  · exact r1_start_clear_except hp i hi

/-! ## E phase, R = 9/g5 (paid `Parent2529Phases/Moves`; x3: 9*g3 ≤ 45 ≤ 7*g5) -/

theorem r1_E_clear_except {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hi4 : i ≠ 4) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

theorem r1_E_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 4 ≤ 7*g 5) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 5) 0 <;> norm_num <;> linarith

theorem r1_E_top_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : ¬(31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5)) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  by_cases hle : 9*g 6 ≤ 31*g 5
  · apply ratio_clear hpos 3 <;> norm_num <;> linarith
  · have hhi : 33*g 5 ≤ 9*g 6 := by
      by_contra hh
      apply hc
      constructor <;> linarith
    apply ratio_clear hpos 4 <;> norm_num <;> linarith

theorem r1_E_x4_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 5 < 9*g 4) :
    InWay (g 4) (9/g 5/8) ∧ nextOpening (g 4) (9/g 5/8) = 9/g 4/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 4) (C := 9) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 4) (9/g 5/8) = (((1:ℤ):ℝ)+1/8)/g 4 := h.2
       _ = 9/g 4/8 := by ring

theorem r1_E_top_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5) :
    InWay (g 6) (9/g 5/8) ∧ nextOpening (g 6) (9/g 5/8) = 33/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 4 (by norm_num; exact hz.1) (by norm_num; exact hz.2)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 5/8) = (((4:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 33/g 6/8 := by ring

theorem r1_E_top_zone_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 6) (9/g 5/8)) :
    31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 := by
  by_contra hn
  exact (not_lt_of_ge (r1_E_top_clear hp hn)) hw

theorem r1_E_move_to_A {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 5 < 9*g 4) :
    IsMove (readings g) (9/g 5/8) (9/g 4/8) := by
  have h4 := r1_E_x4_phase hp hz
  apply parent_move_of_latest_candidate (R := 9/g 5) (T := 9/g 4) 4 h4.1 ?_ h4.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi4 : i = 4
  · subst i; rw [h4.2]
  · by_cases hi6 : i = 6
    · subst i
      rw [(r1_E_top_phase hp (r1_E_top_zone_of_way hp hw)).2]
      have hb := hp
      rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
      have hcomp : 33/g 6 ≤ 9/g 4 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 4)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · exact ((not_lt_of_ge (r1_E_clear_except hp i hi4 hi6)) hw).elim

theorem r1_E_move_to_F {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 4 ≤ 7*g 5)
    (hz : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5) :
    IsMove (readings g) (9/g 5/8) (33/g 6/8) := by
  have ht := r1_E_top_phase hp hz
  apply parent_move_of_unique_blocker (R := 9/g 5) (T := 33/g 6) 6 ht.1 ?_ ht.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi4 : i = 4
    · subst i; exact ((not_lt_of_ge (r1_E_x4_clear hp hc)) hw).elim
    · exact ((not_lt_of_ge (r1_E_clear_except hp i hi4 hi6)) hw).elim

theorem r1_E_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 4 ≤ 7*g 5)
    (hn : ¬(31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5)) :
    step (readings g) (9/g 5/8) = 9/g 5/8 := by
  apply parent_step_eq_of_clear (R := 9/g 5)
  intro i
  apply not_lt_of_ge
  by_cases hi4 : i = 4
  · subst i; exact r1_E_x4_clear hp hc
  · by_cases hi6 : i = 6
    · subst i; exact r1_E_top_clear hp hn
    · exact r1_E_clear_except hp i hi4 hi6

/-! ## F phase, R = 33/g6 (paid; x3: 33*g3 ≤ 165 ≤ 7*g6) -/

theorem r1_F_clear_except {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hentry : 9*g 6 < 33*g 5)
    (i : Fin 7) (hi4 : i ≠ 4) :
    (1/8:ℝ) ≤ distInt (g i*(33/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(33/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(33/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(33/g 6/8))
    apply ratio_clear hpos 4 <;> norm_num <;> linarith

theorem r1_F_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 33*g 4 ≤ 7*g 6) :
    (1/8:ℝ) ≤ distInt (g 4*(33/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 6) 0 <;> norm_num <;> linarith

theorem r1_F_x4_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 6 < 33*g 4) :
    InWay (g 4) (33/g 6/8) ∧ nextOpening (g 4) (33/g 6/8) = 9/g 4/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 4) (C := 33) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 1 (by norm_num; exact hz) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 4) (33/g 6/8) = (((1:ℤ):ℝ)+1/8)/g 4 := h.2
       _ = 9/g 4/8 := by ring

theorem r1_F_move_to_A {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hentry : 9*g 6 < 33*g 5) (hz : 7*g 6 < 33*g 4) :
    IsMove (readings g) (33/g 6/8) (9/g 4/8) := by
  have h4 := r1_F_x4_phase hp hz
  apply parent_move_of_unique_blocker (R := 33/g 6) (T := 9/g 4) 4 h4.1 ?_ h4.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi4 : i = 4
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (r1_F_clear_except hp hentry i hi4)) hw).elim

theorem r1_F_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hentry : 9*g 6 < 33*g 5) (hc : 33*g 4 ≤ 7*g 6) :
    step (readings g) (33/g 6/8) = 33/g 6/8 := by
  apply parent_step_eq_of_clear (R := 33/g 6)
  intro i
  apply not_lt_of_ge
  by_cases hi4 : i = 4
  · subst i; exact r1_F_x4_clear hp hc
  · exact r1_F_clear_except hp hentry i hi4

/-! ## A phase, R = 9/g4. New: x3 may be in the way (first lap). -/

theorem r1_A_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hi3 : i ≠ 3) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

/-- x3 clear at A: either the paid guard, or the tie face g3 = g4 (= 5),
where x3's reading is exactly 9 (the closed boundary of lap 1's exit). -/
theorem r1_A_x3_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 3 ≤ 7*g 4 ∨ g 3 = g 4) :
    (1/8:ℝ) ≤ distInt (g 3*(9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  rcases hc with hc | hc
  · apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith

theorem r1_x3_clear_case {g : Fin 7 → ℝ} (h34 : g 3 ≤ g 4)
    (hx3 : ¬(7*g 4 < 9*g 3 ∧ g 3 < g 4)) :
    9*g 3 ≤ 7*g 4 ∨ g 3 = g 4 := by
  by_cases h : 9*g 3 ≤ 7*g 4
  · exact Or.inl h
  · right
    have h1 : 7*g 4 < 9*g 3 := lt_of_not_ge h
    by_contra hne
    exact hx3 ⟨h1, lt_of_le_of_ne h34 hne⟩

/-- The new handover's phase: x3 in the way at A on lap 1, next opening 9/g3. -/
theorem r1_A_x3_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 4 < 9*g 3) (hlt : g 3 < g 4) :
    InWay (g 3) (9/g 4/8) ∧ nextOpening (g 3) (9/g 4/8) = 9/g 3/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 3) (C := 9) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 3) (9/g 4/8) = (((1:ℤ):ℝ)+1/8)/g 3 := h.2
       _ = 9/g 3/8 := by ring

theorem r1_A_top_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hn : ¬(39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4)) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  by_cases hle : 9*g 6 ≤ 39*g 4
  · apply ratio_clear hpos 4 <;> norm_num <;> linarith
  · have hhi : 41*g 4 ≤ 9*g 6 := by
      by_contra hh
      apply hn
      constructor <;> linarith
    apply ratio_clear hpos 5 <;> norm_num <;> linarith

theorem r1_A_top_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4) :
    InWay (g 6) (9/g 4/8) ∧ nextOpening (g 6) (9/g 4/8) = 41/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 5 (by norm_num; exact hz.1) (by norm_num; exact hz.2)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 4/8) = (((5:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 41/g 6/8 := by ring

theorem r1_A_top_zone_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 6) (9/g 4/8)) :
    39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 := by
  by_contra hn
  exact (not_lt_of_ge (r1_A_top_clear hp hn)) hw

/-- Actual handover A → X: x3 is the latest opening (it beats x6 when x6 is
also blocked, because 41*g3 < 9*g6 on Root1Domain). -/
theorem r1_A_move_to_X {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 4 < 9*g 3) (hlt : g 3 < g 4) :
    IsMove (readings g) (9/g 4/8) (9/g 3/8) := by
  have h3 := r1_A_x3_phase hp hz hlt
  apply parent_move_of_latest_candidate (R := 9/g 4) (T := 9/g 3) 3 h3.1 ?_ h3.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi3 : i = 3
  · subst i; rw [h3.2]
  · by_cases hi6 : i = 6
    · subst i
      rw [(r1_A_top_phase hp (r1_A_top_zone_of_way hp hw)).2]
      have hb := hp
      rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
      have hcomp : 41/g 6 ≤ 9/g 3 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 3)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · exact ((not_lt_of_ge (r1_A_clear_core hp i hi3 hi6)) hw).elim

theorem r1_A_move_to_G {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 3 ≤ 7*g 4 ∨ g 3 = g 4)
    (hz : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4) :
    IsMove (readings g) (9/g 4/8) (41/g 6/8) := by
  have ht := r1_A_top_phase hp hz
  apply parent_move_of_unique_blocker (R := 9/g 4) (T := 41/g 6) 6 ht.1 ?_ ht.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi3 : i = 3
    · subst i; exact ((not_lt_of_ge (r1_A_x3_clear hp hc)) hw).elim
    · exact ((not_lt_of_ge (r1_A_clear_core hp i hi3 hi6)) hw).elim

theorem r1_A_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 9*g 3 ≤ 7*g 4 ∨ g 3 = g 4)
    (hn : ¬(39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4)) :
    step (readings g) (9/g 4/8) = 9/g 4/8 := by
  apply parent_step_eq_of_clear (R := 9/g 4)
  intro i
  apply not_lt_of_ge
  by_cases hi3 : i = 3
  · subst i; exact r1_A_x3_clear hp hc
  · by_cases hi6 : i = 6
    · subst i; exact r1_A_top_clear hp hn
    · exact r1_A_clear_core hp i hi3 hi6

/-! ## G phase, R = 41/g6 (paid `Parent2529Terminal` laps 0,0,0,·,1,1,5). -/

theorem r1_G_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hguard : 9*g 6 ≤ 41*g 4) (i : Fin 7) (hi3 : i ≠ 3) :
    (1/8:ℝ) ≤ distInt (g i*(41/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(41/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(41/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(41/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(41/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(41/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(41/g 6/8))
    apply ratio_clear hpos 5 <;> norm_num <;> linarith

theorem r1_G_x3_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hc : 41*g 3 ≤ 7*g 6) :
    (1/8:ℝ) ≤ distInt (g 3*(41/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 6) 0 <;> norm_num <;> linarith

theorem r1_G_x3_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 7*g 6 < 41*g 3) :
    InWay (g 3) (41/g 6/8) ∧ nextOpening (g 3) (41/g 6/8) = 9/g 3/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 3) (C := 41) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 3) (41/g 6/8) = (((1:ℤ):ℝ)+1/8)/g 3 := h.2
       _ = 9/g 3/8 := by ring

theorem r1_G_move_to_X {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hguard : 9*g 6 ≤ 41*g 4) (hz : 7*g 6 < 41*g 3) :
    IsMove (readings g) (41/g 6/8) (9/g 3/8) := by
  have h3 := r1_G_x3_phase hp hz
  apply parent_move_of_unique_blocker (R := 41/g 6) (T := 9/g 3) 3 h3.1 ?_ h3.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi3 : i = 3
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (r1_G_clear_core hp hguard i hi3)) hw).elim

theorem r1_G_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hguard : 9*g 6 ≤ 41*g 4) (hc : 41*g 3 ≤ 7*g 6) :
    step (readings g) (41/g 6/8) = 41/g 6/8 := by
  apply parent_step_eq_of_clear (R := 41/g 6)
  intro i
  apply not_lt_of_ge
  by_cases hi3 : i = 3
  · subst i; exact r1_G_x3_clear hp hc
  · exact r1_G_clear_core hp hguard i hi3

/-! ## X phase, R = 9/g3 (x3's first-lap exit). -/

def XClear (g : Fin 7 → ℝ) : Prop :=
  ¬(15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3) ∧
  ¬(47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3) ∧
  ¬(55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3)

theorem r1_X_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 3/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem r1_X_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hn : ¬(15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3)) :
    (1/8:ℝ) ≤ distInt (g 5*(9/g 3/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  by_cases hle : 9*g 5 ≤ 15*g 3
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · have hhi : 17*g 3 ≤ 9*g 5 := by
      by_contra hh
      apply hn
      constructor <;> linarith
    apply ratio_clear hpos 2 <;> norm_num <;> linarith

theorem r1_X_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hn1 : ¬(47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3))
    (hn2 : ¬(55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3)) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 3/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  by_cases h1 : 9*g 6 ≤ 47*g 3
  · apply ratio_clear hpos 5 <;> norm_num <;> linarith
  · have h1' : 49*g 3 ≤ 9*g 6 := by
      by_contra hh
      apply hn1
      constructor <;> linarith
    by_cases h2 : 9*g 6 ≤ 55*g 3
    · apply ratio_clear hpos 6 <;> norm_num <;> linarith
    · have h2' : 57*g 3 ≤ 9*g 6 := by
        by_contra hh
        apply hn2
        constructor <;> linarith
      apply ratio_clear hpos 7 <;> norm_num <;> linarith

theorem r1_X_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hX : XClear g) :
    step (readings g) (9/g 3/8) = 9/g 3/8 := by
  apply parent_step_eq_of_clear (R := 9/g 3)
  intro i
  apply not_lt_of_ge
  by_cases hi5 : i = 5
  · subst i; exact r1_X_x5_clear hp hX.1
  · by_cases hi6 : i = 6
    · subst i; exact r1_X_x6_clear hp hX.2.1 hX.2.2
    · exact r1_X_clear_core hp i hi5 hi6

/-! ## Words and the main theorem -/

/-- The actual word reaches A (via E directly, or via E then F). -/
def AReached (g : Fin 7 → ℝ) : Prop :=
  7*g 5 < 9*g 4 ∨ (31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 ∧ 7*g 6 < 33*g 4)

/-- The actual word reaches X (from A, or from A through G). -/
def ReachesX (g : Fin 7 → ℝ) : Prop :=
  7 < g 5 ∧ AReached g ∧
    ((7*g 4 < 9*g 3 ∧ g 3 < g 4) ∨
     (39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3))

/-- Everything after A, as actual steps. -/
theorem r1_A_tail {g : Fin 7 → ℝ} (hp : Root1Domain g) (hgt : 7 < g 5)
    (hAR : AReached g) (hX : ReachesX g → XClear g) :
    step (readings g) (9/g 4/8) = 9/g 4/8 ∨
    (step (readings g) (9/g 4/8) = 9/g 3/8 ∧
      step (readings g) (9/g 3/8) = 9/g 3/8) ∨
    (step (readings g) (9/g 4/8) = 41/g 6/8 ∧
      step (readings g) (41/g 6/8) = 41/g 6/8) ∨
    (step (readings g) (9/g 4/8) = 41/g 6/8 ∧
      step (readings g) (41/g 6/8) = 9/g 3/8 ∧
      step (readings g) (9/g 3/8) = 9/g 3/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h34 : g 3 ≤ g 4 := by linarith
  by_cases hx3 : 7*g 4 < 9*g 3 ∧ g 3 < g 4
  · right; left
    exact ⟨parent_step_eq_of_move (R := 9/g 4) (T := 9/g 3)
        (r1_A_move_to_X hp hx3.1 hx3.2),
      r1_X_step_fixed hp (hX ⟨hgt, hAR, Or.inl hx3⟩)⟩
  · have hc := r1_x3_clear_case h34 hx3
    by_cases htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4
    · have hAG := parent_step_eq_of_move (R := 9/g 4) (T := 41/g 6)
        (r1_A_move_to_G hp hc htopA)
      by_cases hx3G : 7*g 6 < 41*g 3
      · right; right; right
        exact ⟨hAG, parent_step_eq_of_move (R := 41/g 6) (T := 9/g 3)
            (r1_G_move_to_X hp htopA.2.le hx3G),
          r1_X_step_fixed hp (hX ⟨hgt, hAR, Or.inr ⟨htopA.1, htopA.2, hx3G⟩⟩)⟩
      · right; right; left
        exact ⟨hAG, r1_G_step_fixed hp htopA.2.le (le_of_not_gt hx3G)⟩
    · left
      exact r1_A_step_fixed hp hc htopA

/-- Main theorem. Root1Domain, with XClear required only where the actual
word reaches X. No counting bridge. -/
theorem root1_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hX : ReachesX g → XClear g) :
    CascadeFixes (readings g) (1/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases h5 : g 5 = 7
  · exact fixes_after_zero_moves (r1_start_step_fixed hp h5)
  · have hgt : 7 < g 5 := lt_of_le_of_ne h5l (Ne.symm h5)
    have hstart := r1_start_step_to_E hp hgt
    by_cases h4clear : 9*g 4 ≤ 7*g 5
    · by_cases htopE : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5
      · have hEF := parent_step_eq_of_move (R := 9/g 5) (T := 33/g 6)
          (r1_E_move_to_F hp h4clear htopE)
        by_cases h4Fbad : 7*g 6 < 33*g 4
        · have hFA := parent_step_eq_of_move (R := 33/g 6) (T := 9/g 4)
            (r1_F_move_to_A hp htopE.2 h4Fbad)
          have hAR : AReached g := Or.inr ⟨htopE.1, htopE.2, h4Fbad⟩
          rcases r1_A_tail hp hgt hAR hX with
            hA | ⟨hAX, hXX⟩ | ⟨hAG, hGG⟩ | ⟨hAG, hGX, hXX⟩
          · exact fixes_after_three_moves hstart hEF hFA hA
          · exact fixes_after_four_moves hstart hEF hFA hAX hXX
          · exact fixes_after_four_moves hstart hEF hFA hAG hGG
          · exact r1_fixes_after_five_moves hstart hEF hFA hAG hGX hXX
        · exact fixes_after_two_moves hstart hEF
            (r1_F_step_fixed hp htopE.2 (le_of_not_gt h4Fbad))
      · exact fixes_after_one_move hstart (r1_E_step_fixed hp h4clear htopE)
    · have hlt : 7*g 5 < 9*g 4 := lt_of_not_ge h4clear
      have hEA := parent_step_eq_of_move (R := 9/g 5) (T := 9/g 4)
        (r1_E_move_to_A hp hlt)
      have hAR : AReached g := Or.inl hlt
      rcases r1_A_tail hp hgt hAR hX with
        hA | ⟨hAX, hXX⟩ | ⟨hAG, hGG⟩ | ⟨hAG, hGX, hXX⟩
      · exact fixes_after_two_moves hstart hEA hA
      · exact fixes_after_three_moves hstart hEA hAX hXX
      · exact fixes_after_three_moves hstart hEA hAG hGG
      · exact fixes_after_four_moves hstart hEA hAG hGX hXX

/-- The accepted V4 guards exclude X, so the guarded family is the case
`ReachesX = False` of the main theorem (consistency, not a new claim). -/
theorem guards_not_reachesX {g : Fin 7 → ℝ}
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) : ¬ ReachesX g := by
  rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, _, h2⟩⟩ <;> linarith

/-- The complement of the V4 guards, with XClear only where X is reached. -/
theorem root1_complement_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (_hcomp : ¬(9*g 3 ≤ 7*g 4 ∧ 41*g 3 ≤ 7*g 6))
    (hX : ReachesX g → XClear g) :
    CascadeFixes (readings g) (1/8) :=
  root1_cascade_fixes hp hX

/-! ## Three exact open boxes in the complement of the V4 guards
Each box: Root1Domain, both or one V4 guard fails, and the stated actual word. -/

/-- Box E: word S→E, fixed at E. Both V4 guards fail. -/
def BoxE (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧ 12/5 < g 1 ∧ g 1 < 5/2 ∧ 27/10 < g 2 ∧ g 2 < 14/5 ∧
  23/5 < g 3 ∧ g 3 < 47/10 ∧ 26/5 < g 4 ∧ g 4 < 53/10 ∧
  38/5 < g 5 ∧ g 5 < 77/10 ∧ 127/5 < g 6 ∧ g 6 < 51/2

/-- Box AX: word S→E→A→X, fixed at X. The A guard fails. -/
def BoxAX (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧ 12/5 < g 1 ∧ g 1 < 5/2 ∧ 27/10 < g 2 ∧ g 2 < 14/5 ∧
  97/20 < g 3 ∧ g 3 < 99/20 ∧ 29/5 < g 4 ∧ g 4 < 59/10 ∧
  71/10 < g 5 ∧ g 5 < 36/5 ∧ 126/5 < g 6 ∧ g 6 < 253/10

/-- Box AGX: word S→E→A→G→X, fixed at X. The A guard holds, the G guard fails. -/
def BoxAGX (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧ 12/5 < g 1 ∧ g 1 < 5/2 ∧ 27/10 < g 2 ∧ g 2 < 14/5 ∧
  443/100 < g 3 ∧ g 3 < 9/2 ∧ 29/5 < g 4 ∧ g 4 < 59/10 ∧
  71/10 < g 5 ∧ g 5 < 36/5 ∧ 129/5 < g 6 ∧ g 6 < 259/10

theorem boxE_facts {g : Fin 7 → ℝ} (hb : BoxE g) :
    Root1Domain g ∧ 7*g 4 < 9*g 3 ∧ 7*g 6 < 41*g 3 ∧
    step (readings g) (1/8) = 9/g 5/8 ∧
    step (readings g) (9/g 5/8) = 9/g 5/8 := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : Root1Domain g := by
    refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  refine ⟨hp, by linarith, by linarith, r1_start_step_to_E hp (by linarith), ?_⟩
  apply r1_E_step_fixed hp (by linarith)
  rintro ⟨ha, hb⟩
  linarith

theorem boxAX_facts {g : Fin 7 → ℝ} (hb : BoxAX g) :
    Root1Domain g ∧ 7*g 4 < 9*g 3 ∧
    step (readings g) (1/8) = 9/g 5/8 ∧
    step (readings g) (9/g 5/8) = 9/g 4/8 ∧
    step (readings g) (9/g 4/8) = 9/g 3/8 ∧
    step (readings g) (9/g 3/8) = 9/g 3/8 := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : Root1Domain g := by
    refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hXc : XClear g := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ <;> linarith
  refine ⟨hp, by linarith, r1_start_step_to_E hp (by linarith),
    parent_step_eq_of_move (R := 9/g 5) (T := 9/g 4) (r1_E_move_to_A hp (by linarith)),
    parent_step_eq_of_move (R := 9/g 4) (T := 9/g 3)
      (r1_A_move_to_X hp (by linarith) (by linarith)),
    r1_X_step_fixed hp hXc⟩

theorem boxAGX_facts {g : Fin 7 → ℝ} (hb : BoxAGX g) :
    Root1Domain g ∧ 9*g 3 ≤ 7*g 4 ∧ 7*g 6 < 41*g 3 ∧
    step (readings g) (1/8) = 9/g 5/8 ∧
    step (readings g) (9/g 5/8) = 9/g 4/8 ∧
    step (readings g) (9/g 4/8) = 41/g 6/8 ∧
    step (readings g) (41/g 6/8) = 9/g 3/8 ∧
    step (readings g) (9/g 3/8) = 9/g 3/8 := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : Root1Domain g := by
    refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hXc : XClear g := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ <;> linarith
  have hA : 9*g 3 ≤ 7*g 4 := by linarith
  have htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 := ⟨by linarith, by linarith⟩
  refine ⟨hp, hA, by linarith, r1_start_step_to_E hp (by linarith),
    parent_step_eq_of_move (R := 9/g 5) (T := 9/g 4) (r1_E_move_to_A hp (by linarith)),
    parent_step_eq_of_move (R := 9/g 4) (T := 41/g 6)
      (r1_A_move_to_G hp (Or.inl hA) htopA),
    parent_step_eq_of_move (R := 41/g 6) (T := 9/g 3)
      (r1_G_move_to_X hp htopA.2.le (by linarith)),
    r1_X_step_fixed hp hXc⟩

#print axioms r1_seq_succ
#print axioms r1_fixes_after_five_moves
#print axioms r1_start_clear_except
#print axioms r1_start_move_to_E
#print axioms r1_start_step_to_E
#print axioms r1_start_step_fixed
#print axioms r1_E_clear_except
#print axioms r1_E_x4_clear
#print axioms r1_E_top_clear
#print axioms r1_E_x4_phase
#print axioms r1_E_top_phase
#print axioms r1_E_top_zone_of_way
#print axioms r1_E_move_to_A
#print axioms r1_E_move_to_F
#print axioms r1_E_step_fixed
#print axioms r1_F_clear_except
#print axioms r1_F_x4_clear
#print axioms r1_F_x4_phase
#print axioms r1_F_move_to_A
#print axioms r1_F_step_fixed
#print axioms r1_A_clear_core
#print axioms r1_A_x3_clear
#print axioms r1_x3_clear_case
#print axioms r1_A_x3_phase
#print axioms r1_A_top_clear
#print axioms r1_A_top_phase
#print axioms r1_A_top_zone_of_way
#print axioms r1_A_move_to_X
#print axioms r1_A_move_to_G
#print axioms r1_A_step_fixed
#print axioms r1_G_clear_core
#print axioms r1_G_x3_clear
#print axioms r1_G_x3_phase
#print axioms r1_G_move_to_X
#print axioms r1_G_step_fixed
#print axioms r1_X_clear_core
#print axioms r1_X_x5_clear
#print axioms r1_X_x6_clear
#print axioms r1_X_step_fixed
#print axioms r1_A_tail
#print axioms root1_cascade_fixes
#print axioms guards_not_reachesX
#print axioms root1_complement_cascade_fixes
#print axioms boxE_facts
#print axioms boxAX_facts
#print axioms boxAGX_facts

end N8Review.ClaudeRoot1Dec3Handover
