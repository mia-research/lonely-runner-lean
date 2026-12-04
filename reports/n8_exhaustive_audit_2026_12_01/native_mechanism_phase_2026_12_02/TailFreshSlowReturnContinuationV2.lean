import TailNewReaderInteractionV3

/-! Local continuation of the fresh-at-C branch when c returns at f's
opening.  The late phase inherited from the old b-return branch supplies a
small absolute endpoint; no global move budget or supplied core-clear fact
is used.  Report-only draft; the root owns compilation. -/
namespace N8Review.TailFreshSlowReturnContinuation
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.TailThirdHandover
open N8Review.TailNewReaderInteraction

/-- The exact late c phase and the incoming `3c<b` face put D and E well
inside the saved no-clear interval. -/
theorem late_phase_endpoint_bound {b c f B C D E : ℝ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hB : B < 9/56) (hBT : 1/8 < B) (hBC : B < C) (hCD : C < D) (hDE : D < E)
    (hcBC : c*(C-B) < 1/4) (hbCD : b*(D-C) < 1/4)
    (hwfD : InWay f D) (hE : E=nextOpening f D)
    (hphase : ∃ K : ℤ, (K : ℝ)+19/24<c*(1/8) ∧ c*(1/8)≤(K : ℝ)+7/8)
    (hslow : 3*c<b) :
    19/3<c ∧ 19<b ∧ D<227/1064 ∧ E<1/3 := by
  obtain ⟨K,hKlo,hKhi⟩ := hphase
  have hcpos : 0<c := by linarith
  have hbpos : 0<b := by linarith
  have hfpos : 0<f := by linarith
  have hKnonneg : (0 : ℤ)≤K := by
    by_contra h
    have hKneg : K≤-1 := by omega
    have hcast : (K : ℝ)≤-1 := by exact_mod_cast hKneg
    have hcTpos : 0<c*(1/8) := by positivity
    linarith
  have hKreal : (0 : ℝ)≤(K : ℝ) := by exact_mod_cast hKnonneg
  have hcLarge : 19/3<c := by nlinarith [hKlo]
  have hbLarge : 19<b := by nlinarith [hslow,hcLarge]
  have hCgap : C-B < 3/76 := by
    by_contra hn
    have hgap : (3/76:ℝ)≤C-B := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_left hgap (show 0≤c by linarith)
    have hprod := mul_lt_mul_of_pos_right hcLarge (show 0<3/76 by norm_num)
    nlinarith [hcBC]
  have hDgap : D-C < 1/76 := by
    have hprod := mul_lt_mul_of_pos_right hbLarge (show 0<1/76 by norm_num)
    by_contra hn
    have hgap : (1/76:ℝ)≤D-C := le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_left hgap (show 0≤b by linarith)
    have hprod := mul_lt_mul_of_pos_right hbLarge (show 0<1/76 by norm_num)
    nlinarith
  have hDbound : D < 227/1064 := by
    have : 9/56 + 3/76 + 1/76 = (227:ℝ)/1064 := by norm_num
    nlinarith
  have hDpos : 1/8<D := by linarith
  obtain ⟨N,hN⟩ := exists_near_int hwfD
  have hNabs := abs_lt.mp hN
  have hNlo : (N : ℝ)-1/8<f*D := by linarith [hNabs.1]
  have hNhi : f*D<(N : ℝ)+1/8 := by linarith [hNabs.2]
  have hfd : (1/8:ℝ)<f*D := by
    have hmul := mul_le_mul_of_nonneg_right hf (show 0≤D by linarith)
    nlinarith
  have hNpos : (1:ℝ)≤(N:ℝ) := by
    by_contra hn
    have hnR : (N:ℝ)<1 := lt_of_not_ge hn
    have hnI : N<1 := by exact_mod_cast hnR
    have hNgt : 0<(N:ℝ) := by linarith [hNhi,hfd]
    have hNI : 0<N := by exact_mod_cast hNgt
    omega
  have hopening : f*E=(N : ℝ)+1/8 := by
    rw [hE,nextOpening_eq hN]
    field_simp
  have hratio : E<(9/7)*D := by
    have hnum : (N:ℝ)+1/8<(9/7)*(f*D) := by nlinarith [hNlo,hNpos]
    have hmul : f*E<(9/7)*(f*D) := by rw [hopening]; exact hnum
    nlinarith [hfpos]
  have hEbound : E<1/3 := by
    have hx : (9/7)*(227/1064)<(1:ℝ)/3 := by norm_num
    nlinarith
  exact ⟨hcLarge,hbLarge,hDbound,hEbound⟩

/-- At this endpoint noBand forces another actual maximum-selected move.
The selected reader cannot be f (at its own opening) or the unit anchor. -/
theorem late_phase_forces_next_max {ds : Finset ℝ} {f D E : ℝ}
    (hno : NoFirstClear ds) (hf : 0<f) (hE : E=nextOpening f D)
    (hElo : 1/8<E) (hEhi : E<1/3) (hfway : InWay f D) :
    ∃ h∈ds, h≠f ∧ h≠1 ∧ InWay h E ∧ IsMove ds E (nextOpening h E) := by
  have hfclear : ¬InWay f E := by
    rw [hE]
    exact not_inWay_at_nextOpening hf
  have h1clear : ¬InWay 1 E := by
    apply not_inWay_iff.mpr
    have hh : (1/8:ℝ)≤distInt E := by
      apply clear_of_window (0:ℤ)
      · norm_num; linarith
      · norm_num; linarith [hEhi]
    simpa only [one_mul] using hh
  have hnE : ¬LonelyAt ds E := by
    have hh := hno (8*E) (by linarith [hElo]) (by linarith [hEhi])
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j E := by
    by_contra hn
    push_neg at hn
    exact hnE (fun j hj => not_inWay_iff.mp (hn j hj))
  obtain ⟨h,hh,hwh,hm⟩ : ∃ h∈ds, InWay h E ∧ IsMove ds E (nextOpening h E) := by
    rcases isMove_step ds E with hfix | ⟨h,hh,hwh,heq,hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact ⟨h,hh,hwh,Or.inr ⟨h,hh,hwh,rfl,by simpa only [heq] using hmax⟩⟩
  refine ⟨h,hh,?_,?_,hwh,hm⟩
  · intro he; subst h; exact hfclear hwh
  · intro he; subst h; exact h1clear hwh

#print axioms late_phase_endpoint_bound
#print axioms late_phase_forces_next_max
end N8Review.TailFreshSlowReturnContinuation
