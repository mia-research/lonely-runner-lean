import TailFreshSlowReturnContinuationV2
import Fresh.NativeComparableFastPair

/-! Local triple-core continuation for the fresh-at-C, slow-c-return branch.
The first closure is the actual-max case in which b is chosen at E. No
supplied all-core-clear premise is used: c is cleared by the paid captured-pair
max rule, f by its inherited own opening, and noBand forces an outsider. -/
namespace N8Review.TailFreshSlowReturnResolution
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshSlowReturnContinuation

private theorem opening_gap_local {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have h := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by rw [nextOpening_eq hN]; field_simp
  exact ⟨lt_nextOpening hs hw,by rw [mul_sub,hopen]; nlinarith [h.1]⟩

private theorem clear_after_own_exit (s U V : ℝ) (N : ℤ)
    (hopen : s*U=(N:ℝ)+1/8) (hUV : U≤V) (htravel : s*(V-U)<3/4) :
    ¬InWay s V := by
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · rw [←hopen]
    exact mul_le_mul_of_nonneg_left hUV (show 0≤s by linarith)
  · rw [←hopen]
    nlinarith

private theorem choose_outsider {ds : Finset ℝ} (hno : NoFirstClear ds)
    (b c f P : ℝ) (hbclear : ¬InWay b P) (hcclear : ¬InWay c P)
    (hfclear : ¬InWay f P) (h1clear : ¬InWay 1 P)
    (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x P ∧
      IsMove ds P (nextOpening x P) := by
  have hn : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hnone
    push Not at hnone
    exact hn (fun j hj => not_inWay_iff.mp (hnone j hj))
  obtain ⟨x,hx,hwx,hm⟩ : ∃ x∈ds, InWay x P ∧ IsMove ds P (nextOpening x P) := by
    rcases isMove_step ds P with hfix | ⟨x,hx,hwx,heq,hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact ⟨x,hx,hwx,Or.inr ⟨x,hx,hwx,rfl,by simpa only [heq] using hmax⟩⟩
  refine ⟨x,hx,?_,?_,?_,?_,hwx,hm⟩
  · intro h; subst x; exact hbclear hwx
  · intro h; subst x; exact hcclear hwx
  · intro h; subst x; exact hfclear hwx
  · intro h; subst x; exact h1clear hwx

/-- If b is the actual next setter at E, the whole incoming triple plus the
anchor clears at F, so the saved noBand premise forces a genuinely new setter. -/
theorem b_selected_at_E_forces_outsider {ds : Finset ℝ}
    (hno : NoFirstClear ds) {b c f E F : ℝ} (hbmem : b∈ds) (hcmem : c∈ds)
    (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hwbE : InWay b E) (hwcE : InWay c E)
    (hmEF : IsMove ds E F) (hF : F=nextOpening b E)
    (N : ℤ) (hopenF : f*E=(N : ℝ)+1/8)
    (hslow : 8*f<3*c) (hcb : 3*c<b)
    (hE : 1/8<E) (hFbound : 1/8<F ∧ F<7/8) :
    ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x F ∧
      IsMove ds F (nextOpening x F) := by
  have horder : nextOpening c E≤F := by
    rcases hmEF with hfix | ⟨s,hs,hws,heq,hmax⟩
    · exact (hfix.1 b hbmem hwbE).elim
    · exact hmax c hcmem hwcE
  have hcleanc : ¬InWay c F :=
    Fresh.NativeComparableFastPair.other_clear_at_max hb hc hwbE hwcE horder
      (by nlinarith [hcb,hc])
  have hgap := opening_gap_local hb hwbE
  have hratio : f/b<1/8 := by
    have hfb : 8*f<b := by linarith [hslow,hcb]
    exact (div_lt_iff₀ hb).2 (by nlinarith)
  have htravel : f*(F-E)<3/4 := by
    have hmul : (f/b)*(b*(F-E))=f*(F-E) := by field_simp [hb.ne']; ring
    have hprod := mul_lt_mul_of_pos_left hgap.2 (show 0<f/b by positivity)
    have hratioU : (f/b)*(1/4)<1/32 := by nlinarith [hratio]
    rw [hmul] at hprod
    nlinarith [hprod,hratioU]
  have hclearf : ¬InWay f F :=
    clear_after_own_exit f E F N hopenF (le_of_lt hgap.1) htravel
  have hclearb : ¬InWay b F := by rw [hF]; exact not_inWay_at_nextOpening hb
  exact choose_outsider hno b c f F hclearb hcleanc hclearf
    (by
      apply not_inWay_iff.mpr
      have hh : (1/8:ℝ)≤distInt F := by
        apply clear_of_window (0:ℤ)
        · norm_num; exact hFbound.1
        · norm_num; linarith [hFbound.2]
      simpa only [one_mul] using hh)
    hFbound.1 hFbound.2

#print axioms clear_after_own_exit
#print axioms choose_outsider
#print axioms b_selected_at_E_forces_outsider
end N8Review.TailFreshSlowReturnResolution
