import Parent2529CascadeCompositionV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 20, 22.

Report-only draft. This extends the checked fast-core tree to the saved
parent-48 domain by a bounded clear-point bridge. It does not claim the new
slow readers preserve the exact first landing word. The bridge to
`CascadeFixes` uses `exists_fixed_of_lonely` [PROVISIONAL: counting tool].
Root owns compilation; this file must not be treated as checked until then.
-/

namespace N8Review.SlowCore2529Extension

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Start
open N8Review.Parent2529Moves
open N8Review.Parent2529AHLanding
open N8Review.Parent2529Terminal

def Parent48 (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧
  3 ≤ g 2 ∧ g 2 ≤ 4 ∧
  3 ≤ g 3 ∧ g 3 ≤ 4 ∧
  5 ≤ g 4 ∧ g 4 ≤ 6 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧
  25 ≤ g 6 ∧ g 6 ≤ 26 ∧
  g 1 ≤ g 2 ∧ g 2 ≤ g 3

noncomputable def reference (g : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![1,2,2,3,g 4,g 5,g 6]

theorem reference_parent {g : Fin 7 → ℝ} (hp : Parent48 g) :
    Parent (reference g) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [reference]
  · norm_num [reference]
  · norm_num [reference]
  · norm_num [reference]
  · norm_num [reference]
  · norm_num [reference]
  · norm_num [reference]
  · simpa [reference] using h4l
  · simpa [reference] using h4u
  · simpa [reference] using h5l
  · simpa [reference] using h5u
  · simpa [reference] using h6l
  · simpa [reference] using h6u
  · norm_num [reference]

theorem slow_clear_window {d R : ℝ}
    (hdlo : 1 ≤ d) (hdhi : d ≤ 4) (hRlo : 1 ≤ R) (hRhi : R ≤ 7/4) :
    (1/8 : ℝ) ≤ distInt (d * (R/8)) := by
  have hprodlo : 1 ≤ d*R := by
    have h := mul_le_mul hdlo hRlo (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : (0:ℝ) ≤ d)
    nlinarith
  have hprodhi : d*R ≤ 7 := by
    have h := mul_le_mul hdhi hRhi (by linarith : (0:ℝ) ≤ R)
      (by norm_num : (0:ℝ) ≤ 4)
    nlinarith
  have he : d * (R/8) = (d*R)/8 := by ring
  rw [he]
  apply clear_of_window 0
  · norm_num
    exact div_le_div_of_nonneg_right hprodlo (by norm_num)
  · norm_num
    exact div_le_div_of_nonneg_right hprodhi (by norm_num)

theorem fast_endpoint_bounds {g : Fin 7 → ℝ} (hp : Parent (reference g)) :
    1 ≤ 9 / g 5 ∧ 9 / g 5 ≤ 7/4 ∧
    1 ≤ 33 / g 6 ∧ 33 / g 6 ≤ 7/4 ∧
    1 ≤ 41 / g 6 ∧ 41 / g 6 ≤ 7/4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hp5 : 0 < g 5 := by linarith
  have hp6 : 0 < g 6 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp5]; linarith
  · rw [div_le_iff₀ hp5]; nlinarith
  · rw [le_div_iff₀ hp6]; linarith
  · rw [div_le_iff₀ hp6]; nlinarith
  · rw [le_div_iff₀ hp6]; linarith
  · rw [div_le_iff₀ hp6]; nlinarith

theorem A_after_E_bounds {g : Fin 7 → ℝ} (hp : Parent (reference g))
    (hblock : 7*g 5 < 9*g 4) : 1 ≤ 9/g 4 ∧ 9/g 4 ≤ 7/4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hp4 : 0 < g 4 := by linarith
  constructor
  · rw [le_div_iff₀ hp4]; linarith
  · rw [div_le_iff₀ hp4]
    nlinarith [hblock]

theorem A_after_F_bounds {g : Fin 7 → ℝ} (hp : Parent (reference g))
    (hblock : 7*g 6 < 33*g 4) : 1 ≤ 9/g 4 ∧ 9/g 4 ≤ 7/4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hp4 : 0 < g 4 := by linarith
  constructor
  · rw [le_div_iff₀ hp4]; linarith
  · rw [div_le_iff₀ hp4]
    nlinarith [hblock]

theorem ref_fixed_clear {g : Fin 7 → ℝ} (hp : Parent g) {R : ℝ}
    (hfix : step (readings g) (R/8) = R/8) :
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (R/8)) := by
  have hpos : ∀ d ∈ readings g, 0 < d := by
    intro d hd
    obtain ⟨i, hi⟩ := reading_index_of_mem hd
    rw [← hi]
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
    fin_cases i
    · rw [h0]; norm_num
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  have hm : IsMove (readings g) (R/8) (R/8) := by
    rw [← hfix]
    exact isMove_step _ _
  have hlonely := (isMove_self_iff hpos).mp hm
  intro i
  exact hlonely (g i) (reading_mem g i)

theorem parent48_slow_bounds {g : Fin 7 → ℝ} (hp : Parent48 g) (i : Fin 7)
    (hi : i.val ≤ 3) : 1 ≤ g i ∧ g i ≤ 4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  fin_cases i
  · rw [h0]; norm_num
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · norm_num at hi

theorem extended_clear_from_reference {g : Fin 7 → ℝ} (hp : Parent48 g) {R : ℝ}
    (hRlo : 1 ≤ R) (hRhi : R ≤ 7/4)
    (href : ∀ i, (1/8 : ℝ) ≤ distInt (reference g i * (R/8))) :
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (R/8)) := by
  intro i
  by_cases hi : i.val ≤ 3
  · obtain ⟨hdlo,hdhi⟩ := parent48_slow_bounds hp i hi
    exact slow_clear_window hdlo hdhi hRlo hRhi
  · have hi4 : 4 ≤ i.val := by omega
    have heq : g i = reference g i := by
      fin_cases i
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · rfl
      · rfl
      · rfl
    rw [heq]
    exact href i

/-! The fast-only decision tree selects an actual fixed endpoint for its
reference vector. These are exactly the saved E/F/A/G branches; the numerical
bounds use only g4–g6 and the incoming A/H guards. -/
theorem reference_bounded_terminal {g : Fin 7 → ℝ} (hp : Parent48 g) :
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ 7/4 ∧
      step (readings (reference g)) (R/8) = R/8 := by
  have hpr := reference_parent hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases h5 : g 5 = 7
  · have hfix := start_step_fixed hpr (by simpa [reference] using h5)
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    simpa [reference] using hfix
  · have hgt : 7 < g 5 := lt_of_le_of_ne h5l (Ne.symm h5)
    have hfast := fast_endpoint_bounds hpr
    by_cases h4clear : 9*g 4 ≤ 7*g 5
    · by_cases htopE : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5
      · by_cases h4Fbad : 7*g 6 < 33*g 4
        · have h36 : 36 ≤ 7*g 4 := by nlinarith
          by_cases htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4
          · have hAGG := x4_landing_step_and_terminal hpr h36 htopA.1 htopA.2
            refine ⟨41/g 6, hfast.2.2.2.2.1, hfast.2.2.2.2.2, ?_⟩
            exact hAGG.2
          · have hfix := x4_landing_step_fixed hpr h36 htopA
            refine ⟨9/g 4, (A_after_F_bounds hpr h4Fbad).1,
              (A_after_F_bounds hpr h4Fbad).2, ?_⟩
            exact hfix
        · have hfix := F_step_fixed hpr htopE.2 (le_of_not_gt h4Fbad)
          refine ⟨33/g 6, hfast.2.2.1, hfast.2.2.2.1, ?_⟩
          exact hfix
      · have hfix := E_step_fixed hpr h4clear htopE
        refine ⟨9/g 5, hfast.1, hfast.2.1, ?_⟩
        exact hfix
    · have hEA := E_move_to_A hpr (lt_of_not_ge h4clear)
      have h36 : 36 ≤ 7*g 4 := by nlinarith
      by_cases htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4
      · have hAGG := x4_landing_step_and_terminal hpr h36 htopA.1 htopA.2
        refine ⟨41/g 6, hfast.5.1, hfast.5.2.1, ?_⟩
        exact hAGG.2
      · have hfix := x4_landing_step_fixed hpr h36 htopA
        refine ⟨9/g 4, (A_after_E_bounds hpr (lt_of_not_ge h4clear)).1,
          (A_after_E_bounds hpr (lt_of_not_ge h4clear)).2, ?_⟩
        exact hfix

theorem parent48_cascade_fixes {g : Fin 7 → ℝ} (hp : Parent48 g) :
    CascadeFixes (readings g) (1/8) := by
  obtain ⟨R,hRlo,hRhi,hfix⟩ := reference_bounded_terminal hp
  have href := ref_fixed_clear (reference_parent hp) hfix
  have hclear := extended_clear_from_reference hp hRlo hRhi href
  have hpos : ∀ d ∈ readings g, 0 < d := by
    intro d hd
    obtain ⟨i, hi⟩ := reading_index_of_mem hd
    rw [← hi]
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    fin_cases i
    · rw [h0]; norm_num
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  have hlonely : LonelyAt (readings g) (R/8) := hclear
  /- [PROVISIONAL: counting tool] `exists_fixed_of_lonely` transports the
  bounded clear endpoint to the actual native cascade sequence. -/
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely hpos (by norm_num)
    hlonely (by nlinarith)
  exact ⟨cascadeSeq (readings g) (1/8), cascadeSeq_zero _ _,
    cascadeSeq_isMove _ _, N, hN⟩

#print axioms slow_clear_window
#print axioms reference_bounded_terminal
#print axioms parent48_cascade_fixes

end N8Review.SlowCore2529Extension
