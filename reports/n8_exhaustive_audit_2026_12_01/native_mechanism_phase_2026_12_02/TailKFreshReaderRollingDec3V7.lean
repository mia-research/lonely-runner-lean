import TailKFreshReaderRollingDec3V3
import TailKFreshReaderRollingDec3V5

set_option maxHeartbeats 800000

/-! Continue the fresh-pair K selector through the selected reader's own
opening. The endpoint bound is derived from the actual H→J(x)→K(b) word. -/
namespace N8Review.TailKFreshReaderRollingDec3V7
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
open N8Review.ComparableTailFirstMoves
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V5

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by rw [nextOpening_eq hN]; field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

private theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hn
    push Not at hn
    exact hnot (fun j hj => not_inWay_iff.mp (hn j hj))
  rcases isMove_step ds P with hfix | ⟨q,hq,hwq,heq,hmax⟩
  · exact (hfix.1 j hj hwj).elim
  · exact ⟨q,hq,hwq,Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩⟩

/-- Exact K endpoint from the actual H→J(x)→K(b) openings. This sharper
bound keeps either fresh reader's own next opening strictly inside the saved
clear window. -/
theorem actual_HJK_endpoint_bound {b x H J K : ℝ}
    (hb19 : 19<b) (hxlower : 1≤x)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwbJ : InWay b J) (hK : K=nextOpening b J) :
    1/8<K ∧ K<2869/4332 := by
  have hx : 0<x := by linarith
  have hb : 0<b := by linarith
  have hHJ : H<J := by rw [hJ]; exact lt_nextOpening hx hwxH
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwbJ
  have hxgap : x*(J-H)<1/4 := by
    obtain ⟨N,hN⟩ := exists_near_int hwxH
    have habs := abs_lt.mp hN
    have hopen : x*J=(N:ℝ)+1/8 := by rw [hJ,nextOpening_eq hN]; field_simp
    rw [mul_sub,hopen]
    nlinarith [habs.1]
  have hJgap : J-H<1/4 := by
    have hscale := mul_le_mul_of_nonneg_right hxlower (sub_nonneg.mpr hHJ.le)
    nlinarith [hxgap]
  have hJhi : J<37/57 := by norm_num at *; linarith [hHhi,hJgap]
  have hbGap : b*(K-J)<1/4 := by
    obtain ⟨N,hN⟩ := exists_near_int hwbJ
    have habs := abs_lt.mp hN
    have hopen : b*K=(N:ℝ)+1/8 := by rw [hK,nextOpening_eq hN]; field_simp
    rw [mul_sub,hopen]
    nlinarith [habs.1]
  have hKgap : K-J<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbGap)
  have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
  have hKhi : K<2869/4332 := by
    have hsum : (37:ℝ)/57+1/76=2869/4332 := by norm_num
    linarith [hJhi,lt_trans hKgap hsmallB,hsum]
  exact ⟨hHlo.trans (hHJ.trans hJK),hKhi⟩

/-- If fresh c is selected at K while f is also active, the paid pair law
forces f clear at c's opening. x and the anchor remain clear there, so the
next actual selector is b or another reader outside {c,f,x,1}. -/
theorem c_selected_fresh_pair_forces_next_move
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x J K : ℝ} {N : ℤ}
    (hxlower : 1≤x) (hJK : J<K)
    (hKlo : 1/8<K) (hKhi : K<2869/4332)
    (hc : 0<c) (hf : 0<f) (hx : 0<x)
    (hcmem : c∈ds) (hfmem : f∈ds)
    (hfc : 7*f<3*c) (hcx : 7*x<3*c)
    (hphaseX : x*J=(N:ℝ)+1/8) (hXgapJK : x*(K-J)<1/12)
    (hwcK : InWay c K) (hwfK : InWay f K)
    (hmK : IsMove ds K (nextOpening c K)) :
    ∃ M : ℝ, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
      ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
      ∃ q∈ds, InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1 := by
  let M := nextOpening c K
  obtain ⟨_,hcGap⟩ := opening_gap hc hwcK
  have hKM : K<M := by dsimp [M]; exact lt_nextOpening hc hwcK
  have hcLower : (7:ℝ)/3<c := by nlinarith [hcx]
  have hcSmall : (1/4:ℝ)/c<3/28 := (div_lt_iff₀ hc).2 (by nlinarith [hcLower])
  have hKMgap : M-K<(3:ℝ)/28 := by
    have hgap : c*(M-K)<1/4 := by dsimp [M]; exact hcGap.2
    have hgap' : M-K<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hgap)
    exact lt_trans hgap' hcSmall
  have hMhi : M<7/8 := by
    have hsum : (2869:ℝ)/4332+3/28<7/8 := by norm_num
    linarith [hKhi,hKMgap,hsum]
  have hMlo : 1/8<M := hKlo.trans hKM
  have hJM : J<M := hJK.trans hKM
  have hXgapJM : x*(M-J)<4/21 := by
    have hsum : M-J=(K-J)+(M-K) := by ring
    have hcxratio : x/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [hcx])
    have hpos : 0<c*(M-K) := mul_pos hc (sub_pos.mpr hKM)
    have hp1 := mul_lt_mul_of_pos_right hcxratio hpos
    have hp2 : (3/7:ℝ)*(c*(M-K))<3/28 := by
      have hgap : c*(M-K)<1/4 := by dsimp [M]; exact hcGap.2
      have hh := mul_lt_mul_of_pos_left hgap (by norm_num : (0:ℝ)<3/7)
      nlinarith
    have hmul : (x/c)*(c*(M-K))=x*(M-K) := by field_simp [hc.ne'] <;> ring
    rw [hmul] at hp1
    rw [hsum]
    linarith [hXgapJK,hp1,hp2]
  have hxMphase : x*M=(N:ℝ)+1/8+x*(M-J) := by nlinarith [hphaseX]
  have hxMclear : ¬InWay x M := by
    apply not_inWay_iff.mpr
    apply clear_of_window N
    · push_cast
      have hpos : 0<x*(M-J) := mul_pos hx (sub_pos.mpr hJM)
      linarith [hxMphase,hpos]
    · push_cast
      linarith [hxMphase,hXgapJM]
  have hcMclear : ¬InWay c M := by dsimp [M]; exact not_inWay_at_nextOpening hc
  have hfMclear := c_selected_excludes_f_at_c_opening hc hf hfmem hfc hwcK hwfK hmK
  have h1Mclear : ¬InWay 1 M := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num; linarith [hMlo]
    · norm_num; linarith [hMhi]
  obtain ⟨q,hq,hwq,hmq⟩ := actual_step_at_no_first_clear hno hMlo hMhi
  have hqc : q≠c := by intro he; subst q; exact hcMclear hwq
  have hqf : q≠f := by intro he; subst q; exact hfMclear hwq
  have hqx : q≠x := by intro he; subst q; exact hxMclear hwq
  have hq1 : q≠1 := by intro he; subst q; exact h1Mclear hwq
  exact ⟨M,rfl,hMlo,hMhi,hcMclear,hfMclear,hxMclear,h1Mclear,q,hq,hwq,hmq,hqc,hqf,hqx,hq1⟩

#print axioms opening_gap
#print axioms actual_step_at_no_first_clear
#print axioms actual_HJK_endpoint_bound
#print axioms c_selected_fresh_pair_forces_next_move
end N8Review.TailKFreshReaderRollingDec3V7
