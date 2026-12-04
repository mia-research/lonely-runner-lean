import TailOutsiderDec3V4

set_option maxHeartbeats 800000

/-! Actual-event adapter for the active-at-G outsider continuation. It derives
the short travel and endpoint premises from the b,c,b selector chain itself;
no cleared-core hypothesis is supplied. -/
namespace N8Review.TailOutsiderDec3EntryV6
open Fresh Fresh.Cascade
open N8Review.ComparableTailFirstMoves
open N8Review.TailOutsiderDec3V4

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

theorem actual_prefix_active_G_forces_second_outsider
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x D E F G H J : ℝ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hxlower : 1 ≤ x)
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hxb : x≠b) (hxc : x≠c) (hxf : x≠f) (hx1 : x≠1)
    (hb19 : 19<b) (hc19 : 19/3<c) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hElo : 1/8<E) (hEhi : E<1/3)
    (hwfD : InWay f D) (hE : E=nextOpening f D)
    (hmDE : IsMove ds D E)
    (hwBE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwCF : InWay c F) (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxG : InWay x G) (hwxH : InWay x H)
    (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J) :
    IsMove ds H (nextOpening x H) ∧ 3*b<x ∧ ¬InWay b J ∧ ¬InWay c J ∧
      ¬InWay f J ∧ ¬InWay 1 J ∧
      ∃ y∈ds, y≠b ∧ y≠c ∧ y≠f ∧ y≠x ∧ y≠1 ∧ InWay y J ∧
        IsMove ds J (nextOpening y J) := by
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwBE
  have hFG : F<G := by rw [hG]; exact lt_nextOpening hc hwCF
  have hGH : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
  have hEH : E<H := hEF.trans (hFG.trans hGH)
  have hGlow : 1/8<G := hElo.trans hEF |>.trans hFG
  obtain ⟨N,hN⟩ := exists_near_int hwfD
  have hphaseF : f*E=(N:ℝ)+1/8 := by rw [hE,nextOpening_eq hN]; field_simp
  obtain ⟨L,hL⟩ := exists_near_int hwCF
  have hphaseC : c*G=(L:ℝ)+1/8 := by rw [hG,nextOpening_eq hL]; field_simp
  have hGapBE := opening_gap hb hwBE
  have hGapCF := opening_gap hc hwCF
  have hGapBG := opening_gap hb hwBG
  have hBEprod : b*(F-E)<1/4 := by rw [hF]; exact hGapBE.2
  have hCFprod : c*(G-F)<1/4 := by rw [hG]; exact hGapCF.2
  have hBGprod : b*(H-G)<1/4 := by rw [hH]; exact hGapBG.2
  have hratioCB : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
  have hcGH : c*(H-G)<1/12 := by
    have hprod := mul_lt_mul_of_pos_left hBGprod (show 0<c/b by positivity)
    have hmul : (c/b)*(b*(H-G))=c*(H-G) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hratioCB]
  have hratioFB : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfc,hcb])
  have hratioFC : f/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [hfc])
  have hfFE : f*(F-E)<1/28 := by
    have hprod := mul_lt_mul_of_pos_left hBEprod (show 0<f/b by positivity)
    have hmul : (f/b)*(b*(F-E))=f*(F-E) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hratioFB]
  have hfGF : f*(G-F)<3/28 := by
    have hprod := mul_lt_mul_of_pos_left hCFprod (show 0<f/c by positivity)
    have hmul : (f/c)*(c*(G-F))=f*(G-F) := by field_simp [hc.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hratioFC]
  have hfGH : f*(H-G)<1/28 := by
    have hprod := mul_lt_mul_of_pos_left hBGprod (show 0<f/b by positivity)
    have hmul : (f/b)*(b*(H-G))=f*(H-G) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hratioFB]
  have hfEH : f*(H-E)<5/28 := by
    have hsum : H-E=(F-E)+(G-F)+(H-G) := by ring
    rw [hsum]
    linarith [hfFE,hfGF,hfGH]
  have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
  have hsmallC : (1/4:ℝ)/c<3/76 := (div_lt_iff₀ hc).2 (by nlinarith [hc19])
  have hFgap : F-E<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBEprod)
  have hGgap : G-F<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hCFprod)
  have hHgap : H-G<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBGprod)
  have hFbound : F-E<1/76 := lt_trans hFgap hsmallB
  have hGbound : G-F<3/76 := lt_trans hGgap hsmallC
  have hHbound : H-G<1/76 := lt_trans hHgap hsmallB
  have hGminusE : G-E<1/19 := by
    have hsum : G-E=(F-E)+(G-F) := by ring
    rw [hsum]
    linarith [hFbound,hGbound]
  have hGhi : G<22/57 := by linarith [hEhi,hGminusE]
  have hHboundTime : H<91/228 := by
    have htotal : H-E=(F-E)+(G-F)+(H-G) := by ring
    have hbound : H-E<1/19+1/76 := by
      rw [htotal]
      linarith [hFbound,hGbound,hHbound]
    have htime : H<1/3+1/19+1/76 := by linarith [hEhi,hbound]
    have hfrac : (1:ℝ)/3+1/19+1/76=91/228 := by norm_num
    rw [hfrac] at htime
    exact htime
  have hGHtime : G ≤ H := le_of_lt hGH
  exact active_at_G_forces_second_outsider hno hb hc hf hx hxlower
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hcb hfc hphaseC hphaseF
    (le_of_lt hEH) hGHtime hcGH (by linarith [hfEH]) hGlow hHboundTime
    hwBG hwxG hmGH hH hwxH hmHJ hJ

#print axioms opening_gap
#print axioms actual_prefix_active_G_forces_second_outsider
end N8Review.TailOutsiderDec3EntryV6
