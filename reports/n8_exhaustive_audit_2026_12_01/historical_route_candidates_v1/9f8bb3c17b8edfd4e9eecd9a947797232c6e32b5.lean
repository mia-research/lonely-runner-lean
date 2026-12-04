import Fresh.ArithmeticPlaneChecked
import Fresh.ExactClassicalResidual
import Fresh.CascadeAnchor

namespace Fresh.FiniteRelations

open Fresh.BandNoCarve

/-- The literal cascade started at the pinned opening reaches its first
clear point by the end of the second window. -/
theorem arithmeticPlane_cascade_fixed {c d : ℝ} (hc : 1 ≤ c) (hd : 0 ≤ d) :
    let rates := Finset.univ.image (arithmeticPlane c d)
    ∃ N, Cascade.cascadeSeq rates (1/8) (N+1) = Cascade.cascadeSeq rates (1/8) N ∧
      Cascade.cascadeSeq rates (1/8) N ≤ 15/8 := by
  let rates := Finset.univ.image (arithmeticPlane c d)
  have positive : ∀ r ∈ rates, 0 < r := by
    rintro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    refine Fin.cases (by norm_num [arithmeticPlane,parallelDriftPlane]) (fun j => ?_) i
    change 0 < c+(j : ℝ)*d
    linarith [mul_nonneg (show (0:ℝ) ≤ j by positivity) hd]
  obtain ⟨R,lo,hi,_,clear⟩ := ArithmeticPlaneReplay.arithmeticPlane_clear hc hd
  have good : Cascade.LonelyAt rates (R/8) := by
    rintro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact clear i
  have left : (1/8 : ℝ) ≤ R/8 := by linarith
  obtain ⟨N,hN⟩ := Cascade.exists_fixed_of_lonely positive (by norm_num) good left
  exact ⟨N,hN,((Cascade.fixed_is_first_clear_from positive hN).2.2 _ left good).trans
    (by linarith)⟩

private def secondDifferenceRows : Fin 4 → Fin 7 → ℤ :=
  ![![0,1,-2,1,0,0,0], ![0,0,1,-2,1,0,0],
    ![0,0,0,1,-2,1,0], ![0,0,0,0,1,-2,1]]

/-- This plane really is a pinned component of a rank-four kernel
with coefficients bounded by two. -/
theorem arithmeticPlane_exact_four (c d : ℝ) :
    ChainBoxReplay.ExactFourType 2 (arithmeticPlane c d) := by
  obtain ⟨A, hA⟩ := tableRows_surj secondDifferenceRows (bound := 2)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [secondDifferenceRows])
  refine ⟨A, ?_, ?_⟩
  · rw [hA]
    apply LinearMap.mem_ker.mpr
    funext i
    rw [evaluate_apply]
    fin_cases i <;>
      norm_num [secondDifferenceRows, Fin.sum_univ_succ, arithmeticPlane, parallelDriftPlane] <;> ring
  · rw [hA]
    have onto : Function.Surjective (evaluate secondDifferenceRows) := by
      intro v
      refine ⟨![0,0,0,v 0,v 1+2*v 0,v 2+2*v 1+3*v 0,
        v 3+2*v 2+3*v 1+4*v 0], ?_⟩
      funext i
      rw [evaluate_apply]
      fin_cases i <;> norm_num [secondDifferenceRows, Fin.sum_univ_succ] <;> ring_nf <;> rfl
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fin_fun]

/-- The whole pinned, sorted slice of the second-difference kernel
lands. The four equations force exactly the two-parameter family. -/
theorem secondDifference_kernel_clear {g : Fin 7 → ℝ} (hpin : g 0 = 1)
    (ordered : Monotone g) (kernel : g ∈ LinearMap.ker (evaluate secondDifferenceRows)) :
    BandClearPoint g := by
  let differences : Fin 4 → ℝ :=
    ![g 1-2*g 2+g 3,g 2-2*g 3+g 4,g 3-2*g 4+g 5,g 4-2*g 5+g 6]
  have eval : evaluate secondDifferenceRows g = differences := by
    funext i
    rw [evaluate_apply]
    fin_cases i <;> norm_num [secondDifferenceRows, differences, Fin.sum_univ_succ] <;>
      ring_nf <;> rfl
  have zeros : differences = 0 := eval.symm.trans (LinearMap.mem_ker.mp kernel)
  have h₀ : g 1-2*g 2+g 3 = 0 := congrFun zeros 0
  have h₁ : g 2-2*g 3+g 4 = 0 := congrFun zeros 1
  have h₂ : g 3-2*g 4+g 5 = 0 := congrFun zeros 2
  have h₃ : g 4-2*g 5+g 6 = 0 := congrFun zeros 3
  have he : g = arithmeticPlane (g 1) (g 2-g 1) := by
    funext i
    refine Fin.cases hpin (fun j => ?_) i
    change g j.succ = g 1+(j : ℝ)*(g 2-g 1)
    fin_cases j
    · change g 1 = g 1+((0:ℕ):ℝ)*(g 2-g 1)
      ring
    · change g 2 = g 1+((1:ℕ):ℝ)*(g 2-g 1)
      ring
    · change g 3 = g 1+((2:ℕ):ℝ)*(g 2-g 1)
      norm_num
      linarith only [h₀]
    · change g 4 = g 1+((3:ℕ):ℝ)*(g 2-g 1)
      norm_num
      linarith only [h₀,h₁]
    · change g 5 = g 1+((4:ℕ):ℝ)*(g 2-g 1)
      norm_num
      linarith only [h₀,h₁,h₂]
    · change g 6 = g 1+((5:ℕ):ℝ)*(g 2-g 1)
      norm_num
      linarith only [h₀,h₁,h₂,h₃]
  rw [he]
  apply ArithmeticPlaneReplay.arithmeticPlane_clear
  · exact hpin ▸ ordered (by decide : (0:Fin 7) ≤ 1)
  · exact sub_nonneg.mpr (ordered (by decide : (1:Fin 7) ≤ 2))

/-- Primitive integer sets whose positive real readings are a scaled
copy of the pinned arithmetic plane. -/
def ScaledArithmeticPlane (S : Finset ℕ) : Prop :=
  ∃ m c d : ℝ, 0 < m ∧ 1 ≤ c ∧ 0 ≤ d ∧
    S.image (fun x : ℕ => (x : ℝ)) =
      Finset.univ.image (fun i => m*arithmeticPlane c d i)

/-- The exact plane certificate transports to the integer dispatch,
including cases whose witness has clearance exactly one eighth. -/
theorem clear_scaledArithmeticPlane {S : Finset ℕ} (h : ScaledArithmeticPlane S) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (8:ℝ)⁻¹ ≤ circDist ((d:ℝ)*t) := by
  obtain ⟨m,c,d,hm,hc,hd,he⟩ := h
  obtain ⟨R,low,_,_,clear⟩ := ArithmeticPlaneReplay.arithmeticPlane_clear hc hd
  refine ⟨R/(8*m),div_pos (by linarith) (by positivity),fun q hq => ?_⟩
  have hmem := Finset.mem_image_of_mem (fun x : ℕ => (x : ℝ)) hq
  rw [he] at hmem
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  change m * arithmeticPlane c d i = (q : ℝ) at hi
  rw [← hi, show m * arithmeticPlane c d i * (R / (8 * m)) =
    arithmeticPlane c d i * (R/8) by field_simp [hm.ne'], Fresh.NativeOrders.circDist_eq]
  simpa only [one_div] using clear i

/-- Classical isolation follows from the bounded primitive residual
after the arithmetic-plane cases have been discharged. The numeric
bound is the existing explicit character-cutoff route. -/
theorem classical_eight_of_bounded_remaining_profiles
    (cover : ∀ S : Finset ℕ, OpenResidual S → ¬ ScaledArithmeticPlane S →
      (∀ d ∈ S, 0 < d ∧ d ≤ 47650086822417979408803447579869184) →
      ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (8:ℝ)⁻¹ ≤ circDist ((d : ℝ)*t)) :
    LRC.Spec.ExistenceAt8_cascade ∧ LonelyRunnerEight := by
  apply classical_eight_of_bounded_open_residual
  intro S hS hb
  by_cases hAP : ScaledArithmeticPlane S
  · exact clear_scaledArithmeticPlane hAP
  · exact cover S hS hAP (by norm_num at hb ⊢; exact hb)

#print axioms arithmeticPlane_cascade_fixed
#print axioms arithmeticPlane_exact_four
#print axioms secondDifference_kernel_clear
#print axioms classical_eight_of_bounded_remaining_profiles

end Fresh.FiniteRelations
