import TailThirdHandoverV2
import Fresh.Cascade
import Fresh.Localisation

set_option maxHeartbeats 800000

/-! Continuation after the accepted b,c,b,f,b,c,b prefix, restricted to the
actual slice where the H-outsider x was already in the way at G. The paired
return law then forces a second distinct outsider. The complementary slice
(x clear at G) is deliberately not asserted here. -/
namespace N8Review.TailOutsiderDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailThirdHandover

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0 < nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

private theorem clear_from_opening {s P Q : ℝ} {N : ℤ}
    (hphase : s*P=(N:ℝ)+1/8) (hs : (0:ℝ) ≤ s) (hPQ : P ≤ Q)
    (htravel : s*(Q-P)<3/4) : ¬InWay s Q := by
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · rw [←hphase]
    exact mul_le_mul_of_nonneg_left hPQ hs
  · have hmul : s*Q=s*P+s*(Q-P) := by ring
    rw [hphase] at hmul
    nlinarith [hmul,htravel]

private theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ y∈ds, InWay y P ∧ IsMove ds P (nextOpening y P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hn
    push Not at hn
    exact hnot (fun j hj => not_inWay_iff.mp (hn j hj))
  rcases isMove_step ds P with hfix | ⟨y,hy,hwy,heq,hmax⟩
  · exact (hfix.1 j hj hwj).elim
  · exact ⟨y,hy,hwy,Or.inr ⟨y,hy,hwy,rfl,by simpa only [heq] using hmax⟩⟩

/-- If the outsider selected at H was also active at G, the paid pair-return
law forces 3b<x. Hence b is clear at x's opening J. The accepted H-branch
travel bounds and 7f<3c<b keep c and f clear there as well; the local endpoint
bound keeps the anchor clear. NoFirstClear then forces a second outsider at J.

The assumptions `hphaseC`, `hphaseF`, `hcGH`, and `hfEH` are the exact
own-opening and short-travel facts supplied by the accepted b,c,b,f,b,c,b
selector branch. They are not an independently asserted core-clear package. -/
theorem active_at_G_forces_second_outsider
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x E G H J : ℝ} (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hx : 0<x) (hxlower : 1 ≤ x)
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hxb : x≠b) (hxc : x≠c) (hxf : x≠f) (hx1 : x≠1)
    (hcb : 3*c<b) (hfc : 7*f<3*c)
    {L N : ℤ} (hphaseC : c*G=(L:ℝ)+1/8)
    (hphaseF : f*E=(N:ℝ)+1/8) (hEG : E ≤ H) (hGHtime : G ≤ H)
    (hcGH : c*(H-G)<1/12) (hfEH : f*(H-E)<5/14)
    (hGlow : 1/8<G) (hHbound : H<91/228)
    (hwBG : InWay b G) (hwxG : InWay x G)
    (hmGH : IsMove ds G H) (hH : H=nextOpening b G)
    (hwxH : InWay x H) (hmHJ : IsMove ds H J)
    (hJ : J=nextOpening x H) :
    IsMove ds H (nextOpening x H) ∧ 3*b<x ∧ ¬InWay b J ∧ ¬InWay c J ∧ ¬InWay f J ∧ ¬InWay 1 J ∧
      ∃ y∈ds, y≠b ∧ y≠c ∧ y≠f ∧ y≠x ∧ y≠1 ∧ InWay y J ∧
        IsMove ds J (nextOpening y J) := by
  have hmG : IsMove ds G (nextOpening b G) := by simpa [hH] using hmGH
  have hwxH' : InWay x (nextOpening b G) := by simpa [hH] using hwxH
  have hpair := returned_second_excludes_first hb hx hxmem hwBG hwxG hmG hwxH'
  have hmSelected : IsMove ds H (nextOpening x H) := by simpa [hJ] using hmHJ
  have hbx : 3*b<x := hpair.1
  have hbclear : ¬InWay b J := by
    rw [hJ,hH]
    exact hpair.2
  have hjgap := opening_gap hx hwxH
  have hJafter : H<J := by rw [hJ]; exact lt_nextOpening hx hwxH
  have hxtravel : x*(J-H)<1/4 := by rw [hJ]; exact hjgap.2
  have hJHpos : 0<J-H := sub_pos.mpr hJafter
  have hscaledpos : 0<x*(J-H) := mul_pos hx hJHpos
  have hcRatio : c/x<1/9 := by
    have h3 : 9*c<x := by nlinarith [hcb,hbx]
    exact (div_lt_iff₀ hx).2 (by nlinarith [h3])
  have hfRatio : f/x<1/21 := by
    have h21 : 21*f<x := by nlinarith [hfc,hcb,hbx]
    exact (div_lt_iff₀ hx).2 (by nlinarith [h21])
  have hcHJ : c*(J-H)<1/36 := by
    have hprod := mul_lt_mul_of_pos_right hcRatio hscaledpos
    have hcancel : (c/x)*(x*(J-H))=c*(J-H) := by field_simp [ne_of_gt hx] <;> ring
    rw [hcancel] at hprod
    nlinarith [hxtravel]
  have hfHJ : f*(J-H)<1/84 := by
    have hprod := mul_lt_mul_of_pos_right hfRatio hscaledpos
    have hcancel : (f/x)*(x*(J-H))=f*(J-H) := by field_simp [ne_of_gt hx] <;> ring
    rw [hcancel] at hprod
    nlinarith [hxtravel]
  have hGJ : G ≤ J := le_trans hGHtime (le_of_lt hJafter)
  have hcClear : ¬InWay c J := by
    apply clear_from_opening hphaseC hc.le hGJ
    have hgap : J-G=(H-G)+(J-H) := by ring
    rw [hgap]
    nlinarith [hcGH,hcHJ]
  have hfClear : ¬InWay f J := by
    apply clear_from_opening hphaseF hf.le (le_trans hEG (le_of_lt hJafter))
    have htotal : J-E=(H-E)+(J-H) := by ring
    rw [htotal]
    nlinarith [hfEH,hfHJ]
  have hJlo : 1/8<J := (lt_of_lt_of_le hGlow hGHtime).trans hJafter
  have hJhi : J<7/8 := by
    have hgap : J-H < 1/4 := by
      have hscale := mul_le_mul_of_nonneg_right hxlower (sub_nonneg.mpr hJafter.le)
      nlinarith [hscale,hxtravel]
    nlinarith [hHbound,hgap]
  have hanchor : ¬InWay 1 J := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num
      linarith
    · norm_num
      linarith
  obtain ⟨y,hymem,hyway,hmJ⟩ := actual_step_at_no_first_clear hno hJlo hJhi
  have hyb : y≠b := by intro heq; subst y; exact hbclear hyway
  have hyc : y≠c := by intro heq; subst y; exact hcClear hyway
  have hyf : y≠f := by intro heq; subst y; exact hfClear hyway
  have hyx : y≠x := by intro heq; subst y; exact (not_inWay_at_nextOpening hx) (by simpa [hJ] using hyway)
  have hy1 : y≠1 := by intro heq; subst y; exact hanchor hyway
  exact ⟨hmSelected,hbx,hbclear,hcClear,hfClear,hanchor,y,hymem,hyb,hyc,hyf,hyx,hy1,hyway,hmJ⟩

#print axioms opening_gap
#print axioms clear_from_opening
#print axioms actual_step_at_no_first_clear
#print axioms active_at_G_forces_second_outsider
end N8Review.TailOutsiderDec3V4
