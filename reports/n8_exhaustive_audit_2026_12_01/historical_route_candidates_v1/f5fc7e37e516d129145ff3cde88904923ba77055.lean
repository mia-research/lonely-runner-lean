import Fresh.AdditivePlaneChecked
import Fresh.ArithmeticPlaneClassical

namespace Fresh.FiniteRelations

open Fresh.BandNoCarve

/-- Integer equations for the four readings derived from the two parameters. -/
def additiveRows : Fin 4 → Fin 7 → ℤ :=
  ![![0,-1,-1,1,0,0,0], ![0,-2,-1,0,1,0,0],
    ![0,-1,-2,0,0,1,0], ![0,-2,-2,0,0,0,1]]

/-- The four additive relations are independent, with a unit minor
in the four derived readings. -/
theorem additivePlane_exact_four (c d : ℝ) :
    ChainBoxReplay.ExactFourType 2 (AdditivePlane.readings c d) := by
  obtain ⟨A,hA⟩ := tableRows_surj additiveRows (bound := 2)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [additiveRows])
  refine ⟨A, ?_, ?_⟩
  · rw [hA]
    apply LinearMap.mem_ker.mpr
    funext i
    rw [evaluate_apply]
    fin_cases i <;>
      norm_num [additiveRows,Fin.sum_univ_succ,AdditivePlane.readings] <;> ring
  · rw [hA]
    have onto : Function.Surjective (evaluate additiveRows) := by
      intro v
      refine ⟨![0,0,0,v 0,v 1,v 2,v 3],?_⟩
      funext i
      rw [evaluate_apply]
      fin_cases i <;> norm_num [additiveRows,Fin.sum_univ_succ] <;> rfl
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun]

/-- Every normalized, sorted reading in the additive kernel lands. -/
theorem additive_kernel_clear {g : Fin 7 → ℝ} (pin : g 0 = 1)
    (ordered : Monotone g) (kernel : g ∈ LinearMap.ker (evaluate additiveRows)) :
    BandClearPoint g := by
  let differences : Fin 4 → ℝ :=
    ![g 3-g 2-g 1,g 4-g 2-2*g 1,g 5-2*g 2-g 1,g 6-2*g 2-2*g 1]
  have eval : evaluate additiveRows g = differences := by
    funext i
    rw [evaluate_apply]
    fin_cases i <;> norm_num [additiveRows,differences,Fin.sum_univ_succ] <;>
      ring_nf <;> rfl
  have zeros : differences = 0 := eval.symm.trans (LinearMap.mem_ker.mp kernel)
  have h₀ : g 3-g 2-g 1=0 := congrFun zeros 0
  have h₁ : g 4-g 2-2*g 1=0 := congrFun zeros 1
  have h₂ : g 5-2*g 2-g 1=0 := congrFun zeros 2
  have h₃ : g 6-2*g 2-2*g 1=0 := congrFun zeros 3
  have he : g=AdditivePlane.readings (g 2) (g 1) := by
    funext i
    fin_cases i <;> simp [AdditivePlane.readings] <;>
      first | exact pin | linarith only [h₀,h₁,h₂,h₃]
  rw [he]
  exact (AdditivePlane.clear (pin ▸ ordered (by decide : (0:Fin 7) ≤ 1))
    (ordered (by decide : (1:Fin 7) ≤ 2))).band

theorem survivingGlobalTail_excludes_additiveKernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (h : ChainBoxReplay.SurvivingGlobalTail g) :
    g ∉ LinearMap.ker (evaluate additiveRows) :=
  fun member => h.noBand (additive_kernel_clear pin ordered member)

/-- The cascade's first fixed point is at or before the certified opening. -/
theorem additivePlane_cascade_fixed {c d : ℝ} (hd : 1 ≤ d) (hc : d ≤ c) :
    let rates := Finset.univ.image (AdditivePlane.readings c d)
    ∃ N, Cascade.cascadeSeq rates (1/8) (N+1) = Cascade.cascadeSeq rates (1/8) N ∧
      Cascade.cascadeSeq rates (1/8) N ≤ 7/8 := by
  let rates := Finset.univ.image (AdditivePlane.readings c d)
  have positive : ∀ r ∈ rates, 0 < r := by
    rintro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    fin_cases i <;> norm_num [AdditivePlane.readings] <;> linarith
  obtain ⟨t,ht,clear⟩ := AdditivePlane.clear hd hc
  have good : Cascade.LonelyAt rates t := by
    rintro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact clear i
  have left : (1/8 : ℝ) ≤ t := ht.1
  obtain ⟨N,hN⟩ := Cascade.exists_fixed_of_lonely positive (by norm_num) good left
  exact ⟨N,hN,((Cascade.fixed_is_first_clear_from positive hN).2.2 _ left good).trans
    ht.2⟩

/-- Primitive integer sets whose positive readings are a scaled copy
of the pinned additive plane. -/
def ScaledAdditivePlane (S : Finset ℕ) : Prop :=
  ∃ m c d : ℝ, 0 < m ∧ 1 ≤ d ∧ d ≤ c ∧
    S.image (fun x : ℕ => (x : ℝ)) =
      Finset.univ.image (fun i => m*AdditivePlane.readings c d i)

theorem clear_scaledAdditivePlane {S : Finset ℕ} (h : ScaledAdditivePlane S) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (8:ℝ)⁻¹ ≤ circDist ((d:ℝ)*t) := by
  obtain ⟨m,c,d,hm,hd,hc,he⟩ := h
  obtain ⟨R,low,_,_,clear⟩ := (AdditivePlane.clear hd hc).band
  refine ⟨R/(8*m),div_pos (by linarith) (by positivity),fun q hq => ?_⟩
  have hmem := Finset.mem_image_of_mem (fun x : ℕ => (x : ℝ)) hq
  rw [he] at hmem
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  change m * AdditivePlane.readings c d i = (q : ℝ) at hi
  rw [← hi,show m*AdditivePlane.readings c d i*(R/(8*m)) =
    AdditivePlane.readings c d i*(R/8) by field_simp [hm.ne'],Fresh.NativeOrders.circDist_eq]
  simpa only [one_div] using clear i

/-- The explicit classical residual after removing both proved pinned planes. -/
theorem classical_eight_of_bounded_nonplane_profiles
    (cover : ∀ S : Finset ℕ, OpenResidual S → ¬ ScaledArithmeticPlane S →
      ¬ ScaledAdditivePlane S →
      (∀ d ∈ S, 0 < d ∧ d ≤ 47650086822417979408803447579869184) →
      ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (8:ℝ)⁻¹ ≤ circDist ((d:ℝ)*t)) :
    LRC.Spec.ExistenceAt8_cascade ∧ LonelyRunnerEight := by
  apply classical_eight_of_bounded_remaining_profiles
  intro S hs hap hb
  by_cases ha : ScaledAdditivePlane S
  · exact clear_scaledAdditivePlane ha
  exact cover S hs hap ha hb

#print axioms additivePlane_exact_four
#print axioms additivePlane_cascade_fixed
#print axioms classical_eight_of_bounded_nonplane_profiles

end Fresh.FiniteRelations
