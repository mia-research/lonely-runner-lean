import TailPairReturnResolutionV4

/-! Interaction of the forced new reader with the incoming resolved pair.
Source credit: paid own-opening retention/recapture algebra. The new guards
use the correlated c→b→f history, not an assumed clear core. -/
namespace N8Review.TailNewReaderInteraction
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.TailThirdHandover

private theorem exit_data {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    ∃ K : ℤ, s*nextOpening s U=(K : ℝ)+1/8 ∧
      U<nextOpening s U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨K,hK⟩ := exists_near_int hw
  have ho : s*nextOpening s U=(K : ℝ)+1/8 := by
    rw [nextOpening_eq hK]; field_simp
  exact ⟨K,ho,lt_nextOpening hs hw,by nlinarith [(abs_lt.mp hK).1]⟩

/-- Incoming b-return leaves c before K+5/24. Thus the new f-opening
retains c throughout the closed ratio face 3c≤8f. -/
theorem incoming_pair_retains_slow {T b c f : ℝ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hwc : InWay c (nextOpening b T))
    (hwb : InWay b (nextOpening c (nextOpening b T)))
    (hwf : InWay f (nextOpening b (nextOpening c (nextOpening b T))))
    (hs : 3*c<b) (hguard : 3*c≤8*f) :
    ¬ InWay c (nextOpening f (nextOpening b (nextOpening c (nextOpening b T)))) := by
  let B := nextOpening b T
  let C := nextOpening c B
  let D := nextOpening b C
  let E := nextOpening f D
  obtain ⟨K,hcC,hBC,hcinc⟩ := exit_data hc hwc
  obtain ⟨J,hbD,hCD,hbinc⟩ := exit_data hb hwb
  obtain ⟨L,hfE,hDE,hfinc⟩ := exit_data hf hwf
  have hcd : c*(D-C)<1/12 := by
    have hh := mul_lt_mul_of_pos_right hs (sub_pos.mpr hCD)
    change b*(D-C)<1/4 at hbinc
    nlinarith
  have hce : c*(E-D)<2/3 := by
    have hh := mul_le_mul_of_nonneg_right hguard (sub_nonneg.mpr hDE.le)
    change f*(E-D)<1/4 at hfinc
    nlinarith
  have hlo : (K : ℝ)+1/8≤c*E := by
    have hh := mul_pos hc (show 0<E-C by linarith)
    change c*C=(K : ℝ)+1/8 at hcC
    nlinarith
  have hhi : c*E<(K : ℝ)+7/8 := by
    change c*C=(K : ℝ)+1/8 at hcC
    nlinarith
  exact not_inWay_iff.mpr (clear_of_window K hlo hhi.le)

/-- A return of the slower processed reader requires a fresh and much
slower intruder; an already captured intruder would be forced faster. -/
theorem slow_return_requires_fresh_slower {ds : Finset ℝ} {T b c f : ℝ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hfm : f∈ds)
    (hwc : InWay c (nextOpening b T))
    (hwb : InWay b (nextOpening c (nextOpening b T)))
    (hm : IsMove ds (nextOpening c (nextOpening b T))
      (nextOpening b (nextOpening c (nextOpening b T))))
    (hwf : InWay f (nextOpening b (nextOpening c (nextOpening b T))))
    (hs : 3*c<b)
    (hret : InWay c (nextOpening f (nextOpening b (nextOpening c (nextOpening b T))))) :
    8*f<3*c ∧ 8*f<b ∧ ¬ InWay f (nextOpening c (nextOpening b T)) := by
  have hsmall : 8*f<3*c := by
    by_contra hn
    exact incoming_pair_retains_slow hb hc hf hwc hwb hwf hs (le_of_not_gt hn) hret
  refine ⟨hsmall,by linarith,?_⟩
  intro hwfC
  have hfast := (returned_second_excludes_first hb hf hfm hwb hwfC hm hwf).1
  linarith

/-- Applies to the actual repeat-first branch supplied by
normalized_tail_forces_outsider, split by whether f was captured at C.
The old prefix supplies every premise except this explicit origin split. -/
theorem normalized_returned_outsider_forces_new (g : Fin 7 → ℝ)
    (pin : g 0=1) (ordered : Monotone g) (noBand : ¬ SavedBandClearPoint g)
    {b c f : ℝ} (hbmem : b∈Finset.univ.image g) (hcmem : c∈Finset.univ.image g)
    (hfmem : f∈Finset.univ.image g) (hwbT : InWay b (1/8))
    (hwcB : InWay c (nextOpening b (1/8)))
    (hwbC : InWay b (nextOpening c (nextOpening b (1/8))))
    (hslow : 3*c<b)
    (hmCD : IsMove (Finset.univ.image g) (nextOpening c (nextOpening b (1/8)))
      (nextOpening b (nextOpening c (nextOpening b (1/8)))))
    (hwfC : InWay f (nextOpening c (nextOpening b (1/8))))
    (hwfD : InWay f (nextOpening b (nextOpening c (nextOpening b (1/8)))))
    (hmDE : IsMove (Finset.univ.image g) (nextOpening b (nextOpening c (nextOpening b (1/8))))
      (nextOpening f (nextOpening b (nextOpening c (nextOpening b (1/8))))))
    (hDbound : nextOpening b (nextOpening c (nextOpening b (1/8)))<37/56) :
    let D := nextOpening b (nextOpening c (nextOpening b (1/8)))
    let E := nextOpening f D
    3*b<f ∧ ¬ InWay b E ∧ ¬ InWay c E ∧ ¬ InWay f E ∧ ¬ InWay 1 E ∧
      D<E ∧ E<125/168 ∧
      ∃ h∈Finset.univ.image g, h≠b ∧ h≠c ∧ h≠f ∧ h≠1 ∧ InWay h E ∧
        IsMove (Finset.univ.image g) E (nextOpening h E) := by
  classical
  let ds := Finset.univ.image g
  let B := nextOpening b (1/8)
  let C := nextOpening c B
  let D := nextOpening b C
  let E := nextOpening f D
  have hmin : ∀ s : ℝ, s ∈ ds → (1 : ℝ) ≤ s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    simpa only [pin] using ordered (Fin.zero_le i)
  have hpos : ∀ s∈ds, 0<s := by intro s hs; linarith [hmin s hs]
  have hr := returned_second_excludes_first (hpos b hbmem) (hpos f hfmem)
    hfmem hwbC hwfC hmCD hwfD
  have hfast : 3*b<f := hr.1
  have hnb : ¬ InWay b E := hr.2
  have hnc : ¬ InWay c E := incoming_pair_retains_slow
    (hpos b hbmem) (hpos c hcmem) (hpos f hfmem) hwcB hwbC hwfD hslow (by linarith [hpos b hbmem])
  have hnf : ¬ InWay f E := not_inWay_at_nextOpening (hpos f hfmem)
  obtain ⟨K,hfE,hDE,hinc⟩ := exit_data (hpos f hfmem) hwfD
  have hgap : E-D<1/12 := by
    have hthree : 3<f := by linarith [hmin b hbmem]
    have hh := mul_lt_mul_of_pos_right hthree (sub_pos.mpr hDE)
    change f*(E-D)<1/4 at hinc
    nlinarith
  have hEbound : E<125/168 := by change D<37/56 at hDbound; linarith
  have hTB : (1 : ℝ)/8<B := lt_nextOpening (hpos b hbmem) hwbT
  have hBC : B<C := lt_nextOpening (hpos c hcmem) hwcB
  have hCD : C<D := lt_nextOpening (hpos b hbmem) hwbC
  have hElow : (1 : ℝ)/8<E := by linarith
  have hn1 : ¬ InWay 1 E := by
    apply not_inWay_iff.mpr
    have hh : (1/8 : ℝ)≤distInt E := by
      apply clear_of_window (0 : ℤ)
      · norm_num; linarith
      · norm_num; linarith
    simpa only [one_mul] using hh
  have hnE : ¬ LonelyAt ds E := by
    have hh := saved_noBand_supplies_first_clear_exclusion g noBand (8*E)
      (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j E := by
    by_contra hn
    push Not at hn
    exact hnE (fun j hj => not_inWay_iff.mp (hn j hj))
  obtain ⟨h,hh,hwh,hm⟩ : ∃ h∈ds, InWay h E ∧ IsMove ds E (nextOpening h E) := by
    rcases isMove_step ds E with hfix | ⟨h,hh,hwh,heq,hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact ⟨h,hh,hwh,Or.inr ⟨h,hh,hwh,rfl,by simpa only [heq] using hmax⟩⟩
  refine ⟨hfast,hnb,hnc,hnf,hn1,hDE,hEbound,h,hh,?_,?_,?_,?_,hwh,hm⟩
  · intro he; subst h; exact hnb hwh
  · intro he; subst h; exact hnc hwh
  · intro he; subst h; exact hnf hwh
  · intro he; subst h; exact hn1 hwh

#print axioms exit_data
#print axioms incoming_pair_retains_slow
#print axioms slow_return_requires_fresh_slower
#print axioms normalized_returned_outsider_forces_new
end N8Review.TailNewReaderInteraction
