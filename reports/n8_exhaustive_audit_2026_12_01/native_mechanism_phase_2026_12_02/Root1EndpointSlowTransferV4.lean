import Parent2529CascadeCompositionV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 20, 22.

Report-only proof draft for the exact root-1 guarded family. The finite
reference-endpoint membership theorem is the next section to add; this file
already records the exact slow-reader transfer under each endpoint label.
Root owns compilation. No new cascade/data run is involved.
-/

namespace N8Review.Root1EndpointSlowTransfer

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Start
open N8Review.Parent2529Phases N8Review.Parent2529Moves N8Review.Parent2529Terminal
open N8Review.Parent2529AHLanding

def Root1Domain (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧
  2 ≤ g 2 ∧ g 2 ≤ 3 ∧
  4 ≤ g 3 ∧ g 3 ≤ 5 ∧
  5 ≤ g 4 ∧ g 4 ≤ 6 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧
  25 ≤ g 6 ∧ g 6 ≤ 26 ∧
  g 1 ≤ g 2 ∧ g 2 ≤ g 3

def FastEndpoint (g : Fin 7 → ℝ) (R : ℝ) : Prop :=
  R = 1 ∨ R = 9/g 5 ∨ R = 33/g 6 ∨ R = 9/g 4 ∨ R = 41/g 6

noncomputable def reference (g : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![1,2,2,3,g 4,g 5,g 6]

theorem reference_parent {g : Fin 7 → ℝ} (hp : Root1Domain g) :
    Parent (reference g) := by
  rcases hp with ⟨_,_,_,_,_,_,_,h4l,h4u,h5l,h5u,h6l,h6u,_,_⟩
  change (1:ℝ)=1 ∧ 2≤(2:ℝ) ∧ (2:ℝ)≤3 ∧
    2≤(2:ℝ) ∧ (2:ℝ)≤3 ∧ 3≤(3:ℝ) ∧ (3:ℝ)≤4 ∧
    5≤g 4 ∧ g 4≤6 ∧ 7≤g 5 ∧ g 5≤8 ∧ 25≤g 6 ∧ g 6≤26 ∧ (2:ℝ)≤2
  norm_num
  exact ⟨h4l,h4u,h5l,h5u,h6l,h6u⟩

theorem clear_of_product_window {d R : ℝ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hprod : d*R ≤ 7) :
    (1/8 : ℝ) ≤ distInt (d*(R/8)) := by
  have hprodlo : 1 ≤ d*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hR)]
  have he : d*(R/8) = (d*R)/8 := by ring
  rw [he]
  apply clear_of_window (0 : ℤ)
  · norm_num
    exact div_le_div_of_nonneg_right hprodlo (by norm_num)
  · norm_num
    exact div_le_div_of_nonneg_right hprod (by norm_num)

theorem slow_coordinate_bounds {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hi : i.val ≤ 3) : 1 ≤ g i ∧ g i ≤ g 3 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  fin_cases i
  · change 1 ≤ g 0 ∧ g 0 ≤ g 3
    rw [h0]; constructor <;> linarith
  · change 1 ≤ g 1 ∧ g 1 ≤ g 3
    constructor <;> linarith
  · change 1 ≤ g 2 ∧ g 2 ≤ g 3
    constructor <;> linarith
  · change 1 ≤ g 3 ∧ g 3 ≤ g 3
    constructor <;> linarith
  · norm_num at hi
  · norm_num at hi
  · norm_num at hi

theorem endpoint_bounds {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) {R : ℝ}
    (hR : FastEndpoint g R) : 1 ≤ R ∧ R ≤ 7/4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hR with hR | hR | hR | hR | hR
  · rw [hR]; norm_num
  · subst R
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 5)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 5)]; nlinarith
  · subst R
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
  · subst R
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 4)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 4)]; nlinarith [hA]
  · subst R
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith

theorem slow_clear_at_fast_endpoint {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) {R : ℝ}
    (hRtag : FastEndpoint g R) (i : Fin 7) (hi : i.val ≤ 3) :
    (1/8 : ℝ) ≤ distInt (g i*(R/8)) := by
  obtain ⟨hdlo,hdhi⟩ := slow_coordinate_bounds hp i hi
  rcases hRtag with hR | hR | hR | hR | hR
  · subst R
    apply clear_of_product_window hdlo (by norm_num)
    rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,_,_,_,_,_⟩
    nlinarith [hdhi,h3u]
  · subst R
    rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,h5l,h5u,_,_,_,_⟩
    have hp5 : 0 < g 5 := by linarith
    have hRlo : 1 ≤ 9/g 5 := by rw [le_div_iff₀ hp5]; nlinarith
    have he : g i*(9/g 5) = (9*g i)/g 5 := by field_simp
    have hprod : g i*(9/g 5) ≤ 7 := by
      rw [he, div_le_iff₀ hp5]
      nlinarith [hdhi,h3u,h5l]
    exact clear_of_product_window hdlo hRlo hprod
  · subst R
    rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,_,h6l,h6u,_,_⟩
    have hp6 : 0 < g 6 := by linarith
    have hRlo : 1 ≤ 33/g 6 := by rw [le_div_iff₀ hp6]; nlinarith
    have he : g i*(33/g 6) = (33*g i)/g 6 := by field_simp
    have hprod : g i*(33/g 6) ≤ 7 := by
      rw [he, div_le_iff₀ hp6]
      nlinarith [hdhi,h3u,h6l]
    exact clear_of_product_window hdlo hRlo hprod
  · subst R
    rcases hp with ⟨_,_,_,_,_,_,h3u,h4l,h4u,_,_,_,_,_,_⟩
    have hp4 : 0 < g 4 := by linarith
    have hRlo : 1 ≤ 9/g 4 := by rw [le_div_iff₀ hp4]; nlinarith
    have he : g i*(9/g 4) = (9*g i)/g 4 := by field_simp
    have hprod : g i*(9/g 4) ≤ 7 := by
      rw [he, div_le_iff₀ hp4]
      nlinarith [hdhi,h3u,hA]
    exact clear_of_product_window hdlo hRlo hprod
  · subst R
    rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,_,h6l,h6u,_,_⟩
    have hp6 : 0 < g 6 := by linarith
    have hRlo : 1 ≤ 41/g 6 := by rw [le_div_iff₀ hp6]; nlinarith
    have he : g i*(41/g 6) = (41*g i)/g 6 := by field_simp
    have hprod : g i*(41/g 6) ≤ 7 := by
      rw [he, div_le_iff₀ hp6]
      nlinarith [hdhi,h3u,hG]
    exact clear_of_product_window hdlo hRlo hprod

#print axioms slow_coordinate_bounds

#print axioms clear_of_product_window
#print axioms endpoint_bounds
#print axioms slow_clear_at_fast_endpoint

theorem reference_tagged_terminal {r : Fin 7 → ℝ} (hp : Parent r) :
    ∃ R, FastEndpoint r R ∧ step (readings r) (R/8) = R/8 := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have atA (h36 : 36 ≤ 7*r 4) :
      ∃ R, FastEndpoint r R ∧ step (readings r) (R/8) = R/8 := by
    by_cases htopA : 39*r 4 < 9*r 6 ∧ 9*r 6 < 41*r 4
    · obtain ⟨hAG,hGG⟩ := x4_landing_step_and_terminal hp0 h36 htopA.1 htopA.2
      exact ⟨41/r 6, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hGG⟩
    · exact ⟨9/r 4, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        x4_landing_step_fixed hp0 h36 htopA⟩
  by_cases h5 : r 5 = 7
  · exact ⟨1, Or.inl rfl, start_step_fixed hp0 h5⟩
  · by_cases h4clear : 9*r 4 ≤ 7*r 5
    · by_cases htopE : 31*r 5 < 9*r 6 ∧ 9*r 6 < 33*r 5
      · by_cases h4Fbad : 7*r 6 < 33*r 4
        · exact atA (by nlinarith)
        · exact ⟨33/r 6, Or.inr (Or.inr (Or.inl rfl)),
            F_step_fixed hp0 htopE.2 (le_of_not_gt h4Fbad)⟩
      · exact ⟨9/r 5, Or.inr (Or.inl rfl), E_step_fixed hp0 h4clear htopE⟩
    · exact atA (by nlinarith)

theorem root1_reference_and_slow_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) :
    ∃ R, FastEndpoint g R ∧ 1 ≤ R ∧ R ≤ 7/4 ∧
      LonelyAt (readings (reference g)) (R/8) ∧
      ∀ i, (1/8 : ℝ) ≤ distInt (g i*(R/8)) := by
  have hpr := reference_parent hp
  obtain ⟨R,hTag,hStep⟩ := reference_tagged_terminal hpr
  obtain ⟨hRlo,hRhi⟩ := endpoint_bounds hp hA hG hTag
  have hpos : ∀ d ∈ readings (reference g), 0 < d := by
    intro d hd
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi]
    rcases hpr with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
    fin_cases i
    · change 0 < (reference g) 0; rw [h0]; norm_num
    · change 0 < (2:ℝ); norm_num
    · change 0 < (2:ℝ); norm_num
    · change 0 < (3:ℝ); norm_num
    · change 0 < (reference g) 4; linarith
    · change 0 < (reference g) 5; linarith
    · change 0 < (reference g) 6; linarith
  have hm : IsMove (readings (reference g)) (R/8) (R/8) := by
    have hstep := isMove_step (readings (reference g)) (R/8)
    rw [hStep] at hstep
    exact hstep
  have hreference_clear := (isMove_self_iff hpos).mp hm
  refine ⟨R,hTag,hRlo,hRhi,hreference_clear,?_⟩
  intro i
  by_cases hi : i.val ≤ 3
  · exact slow_clear_at_fast_endpoint hp hA hG hTag i hi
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
    exact hreference_clear (reference g i) (reading_mem (reference g) i)

theorem root1_guarded_cascade_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) :
    CascadeFixes (readings g) (1/8) := by
  obtain ⟨R,hRtag,hRlo,hRhi,hrefclear,hclear⟩ :=
    root1_reference_and_slow_clear hp hA hG
  have hpos : ∀ d ∈ readings g, 0 < d := by
    intro d hd
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi]
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    fin_cases i
    · change 0 < g 0; rw [h0]; norm_num
    · change 0 < g 1; linarith
    · change 0 < g 2; linarith
    · change 0 < g 3; linarith
    · change 0 < g 4; linarith
    · change 0 < g 5; linarith
    · change 0 < g 6; linarith
  have hlonely : LonelyAt (readings g) (R/8) := by
    intro d hd
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi]
    exact hclear i
  /- [PROVISIONAL: counting tool] Existing native bounded-clear-point bridge. -/
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely (ds := readings g)
    (t₀ := (1/8 : ℝ)) (s := R/8) hpos (by norm_num)
    hlonely (by nlinarith [hRlo])
  exact ⟨cascadeSeq (readings g) (1/8), cascadeSeq_zero _ _,
    cascadeSeq_isMove _ _, N, hN⟩

def Root1ResidualSlice (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  41/20 < g 1 ∧ g 1 < 43/20 ∧
  23/10 < g 2 ∧ g 2 < 12/5 ∧
  81/20 < g 3 ∧ g 3 < 41/10 ∧
  53/10 < g 4 ∧ g 4 < 27/5 ∧
  149/20 < g 5 ∧ g 5 < 151/20 ∧
  507/20 < g 6 ∧ g 6 < 509/20

theorem root1_residual_slice_domain_and_guards {g : Fin 7 → ℝ}
    (hs : Root1ResidualSlice g) :
    Root1Domain g ∧ 9*g 3 ≤ 7*g 4 ∧ 41*g 3 ≤ 7*g 6 := by
  rcases hs with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  constructor
  · refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · constructor <;> nlinarith

theorem root1_residual_slice_cascade_fixes {g : Fin 7 → ℝ}
    (hs : Root1ResidualSlice g) : CascadeFixes (readings g) (1/8) := by
  obtain ⟨hp,hA,hG⟩ := root1_residual_slice_domain_and_guards hs
  exact root1_guarded_cascade_fixes hp hA hG

#print axioms reference_tagged_terminal
#print axioms root1_reference_and_slow_clear
#print axioms root1_guarded_cascade_fixes
#print axioms root1_residual_slice_domain_and_guards
#print axioms root1_residual_slice_cascade_fixes

end N8Review.Root1EndpointSlowTransfer
