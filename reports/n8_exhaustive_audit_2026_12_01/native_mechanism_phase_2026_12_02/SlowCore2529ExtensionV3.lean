import Parent2529BoundedClearV2

/-! Same paid fast-core endpoints, with all slow readings in [1,4].
The new conclusion is clear-point transport and actual CascadeFixes, not
identity of the first landing word. [PROVISIONAL: counting tool] The existing
exists_fixed_of_lonely bridge is used below without a new counting argument. -/
namespace N8Review.SlowCore2529Extension
open Fresh Fresh.Cascade Fresh.Localisation N8Review.Parent2529CascadeV3
open N8Review.Parent2529BoundedClear

def Extended (g : Fin 7 → ℝ) : Prop :=
  g 0=1 ∧ (∀ i : Fin 7, i.val≤3 → 1≤g i ∧ g i≤4) ∧
  5≤g 4 ∧ g 4≤6 ∧ 7≤g 5 ∧ g 5≤8 ∧ 25≤g 6 ∧ g 6≤26

def Parent48 (g : Fin 7 → ℝ) : Prop :=
  g 0=1 ∧ 2≤g 1 ∧ g 1≤3 ∧ 3≤g 2 ∧ g 2≤4 ∧
  3≤g 3 ∧ g 3≤4 ∧ 5≤g 4 ∧ g 4≤6 ∧ 7≤g 5 ∧ g 5≤8 ∧
  25≤g 6 ∧ g 6≤26 ∧ g 1≤g 2 ∧ g 2≤g 3

noncomputable def reference (g : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![1,2,2,3,g 4,g 5,g 6]

theorem reference_parent {g : Fin 7 → ℝ} (hp : Extended g) : Parent (reference g) := by
  rcases hp with ⟨h0,hs,h4l,h4u,h5l,h5u,h6l,h6u⟩
  change (1 : ℝ)=1 ∧ 2≤(2 : ℝ) ∧ (2 : ℝ)≤3 ∧
    2≤(2 : ℝ) ∧ (2 : ℝ)≤3 ∧ 3≤(3 : ℝ) ∧ (3 : ℝ)≤4 ∧
    5≤g 4 ∧ g 4≤6 ∧ 7≤g 5 ∧ g 5≤8 ∧ 25≤g 6 ∧ g 6≤26 ∧ (2 : ℝ)≤2
  norm_num
  exact ⟨h4l,h4u,h5l,h5u,h6l,h6u⟩

theorem slow_clear_window {d R : ℝ} (hdlo : 1≤d) (hdhi : d≤4)
    (hRlo : 1≤R) (hRhi : R≤7/4) : (1/8 : ℝ)≤distInt (d*(R/8)) := by
  have hlo : 1≤d*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdlo) (sub_nonneg.mpr hRlo)]
  have hhi : d*R≤7 := by
    have hh := mul_le_mul hdhi hRhi (by linarith : (0:ℝ)≤R) (by norm_num : (0:ℝ)≤4)
    nlinarith
  apply clear_of_window (0 : ℤ)
  · norm_num; nlinarith
  · norm_num; nlinarith

theorem extended_positive {g : Fin 7 → ℝ} (hp : Extended g) :
    ∀ d∈readings g, 0<d := by
  rcases hp with ⟨h0,hs,h4l,h4u,h5l,h5u,h6l,h6u⟩
  intro d hd
  obtain ⟨i,rfl⟩ := reading_index_of_mem hd
  by_cases hi : i.val≤3
  · have hh := (hs i hi).1; linarith
  · fin_cases i
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · change 0<g 4; linarith
    · change 0<g 5; linarith
    · change 0<g 6; linarith

theorem extended_clear_point {g : Fin 7 → ℝ} (hp : Extended g) :
    ∃ R : ℝ, 1≤R ∧ R≤7/4 ∧ LonelyAt (readings g) (R/8) := by
  obtain ⟨R,hlo,hhi,href⟩ := parent_bounded_clear (reference_parent hp)
  refine ⟨R,hlo,hhi,?_⟩
  intro d hd
  obtain ⟨i,rfl⟩ := reading_index_of_mem hd
  by_cases hi : i.val≤3
  · have hs := hp.2.1 i hi
    exact slow_clear_window hs.1 hs.2 hlo hhi
  · have heq : g i=reference g i := by
      fin_cases i
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · rfl
      · rfl
      · rfl
    rw [heq]
    exact href (reference g i) (reading_mem (reference g) i)

theorem extended_cascade_fixes {g : Fin 7 → ℝ} (hp : Extended g) :
    CascadeFixes (readings g) (1/8) := by
  obtain ⟨R,hlo,hhi,hclear⟩ := extended_clear_point hp
  -- [PROVISIONAL: counting tool] Existing clear-point-to-cascade bridge.
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely (t₀ := (1/8 : ℝ)) (s := R/8)
    (extended_positive hp) (by norm_num) hclear (by linarith)
  exact ⟨cascadeSeq (readings g) (1/8),cascadeSeq_zero _ _,cascadeSeq_isMove _ _,N,hN⟩

theorem parent48_extended {g : Fin 7 → ℝ} (hp : Parent48 g) : Extended g := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  refine ⟨h0,?_,h4l,h4u,h5l,h5u,h6l,h6u⟩
  intro i hi
  fin_cases i
  · change 1≤g 0 ∧ g 0≤4; rw [h0]; norm_num
  · change 1≤g 1 ∧ g 1≤4; constructor <;> linarith
  · change 1≤g 2 ∧ g 2≤4; constructor <;> linarith
  · change 1≤g 3 ∧ g 3≤4; constructor <;> linarith
  · norm_num at hi
  · norm_num at hi
  · norm_num at hi

theorem parent48_cascade_fixes {g : Fin 7 → ℝ} (hp : Parent48 g) :
    CascadeFixes (readings g) (1/8) := extended_cascade_fixes (parent48_extended hp)

#print axioms reference_parent
#print axioms slow_clear_window
#print axioms extended_positive
#print axioms extended_clear_point
#print axioms extended_cascade_fixes
#print axioms parent48_extended
#print axioms parent48_cascade_fixes
end N8Review.SlowCore2529Extension
