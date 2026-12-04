import TailFreshOutsiderRollingDec3V2

set_option maxHeartbeats 800000

/-! Connect the accepted normalized b,c,b,f history to the returned-b face
of the H-outsider branch. The actual event identities derive H's local
endpoint bound; only x-at-H and b-return-at-J are branch conditions. -/
namespace N8Review.TailFreshOutsiderRollingDec3EntryV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3V2

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  exact ⟨sub_pos.mpr (lt_nextOpening hs hw),by
    rw [mul_sub,hopen]
    nlinarith [habs.1]⟩

/-- Actual normalized E→F(b)→G(c)→H(b)→J(x) entry for the b-return-at-J
subcase. The opened `f` at E and every IsMove are explicit parts of the
history. The only later phase branch is that b is in the way at J. -/
theorem actual_bcf_history_b_return_forces_late_x
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ s : ℝ, s∈ds → (1:ℝ) ≤ s)
    {b c f x D E F G H J : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hxb : x≠b) (hxc : x≠c) (hxf : x≠f) (hx1 : x≠1)
    (hb19 : 19<b) (hc19 : 19/3<c)
    (hElo : 1/8<E) (hEhi : E<1/3)
    (hwfD : InWay f D) (hE : E=nextOpening f D) (hmDE : IsMove ds D E)
    (hwBE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwCF : InWay c F) (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) :
    3*x<b ∧ ¬InWay x G ∧
      (∃ K : ℤ, (K:ℝ)+19/24<x*G ∧ x*G ≤ (K:ℝ)+7/8 ∧
        |x*H-((K:ℝ)+1)|<1/8) ∧
      ¬InWay x J ∧ ¬InWay 1 J ∧
      ∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧
        IsMove ds J (nextOpening q J) ∧ nextOpening b J ≤ nextOpening q J := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hxlower : 1 ≤ x := hmin x hxmem
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwBE
  have hFG : F<G := by rw [hG]; exact lt_nextOpening hc hwCF
  have hGH : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
  have hEH : E<H := hEF.trans (hFG.trans hGH)
  have hHlo : 1/8<H := hElo.trans hEH
  have hGapBE := opening_gap hb hwBE
  have hGapCF := opening_gap hc hwCF
  have hGapBG := opening_gap hb hwBG
  have hBEprod : b*(F-E)<1/4 := by rw [hF]; exact hGapBE.2
  have hCFprod : c*(G-F)<1/4 := by rw [hG]; exact hGapCF.2
  have hBGprod : b*(H-G)<1/4 := by rw [hH]; exact hGapBG.2
  have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
  have hsmallC : (1/4:ℝ)/c<3/76 := (div_lt_iff₀ hc).2 (by nlinarith [hc19])
  have hFgap : F-E<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBEprod)
  have hGgap : G-F<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hCFprod)
  have hHgap : H-G<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBGprod)
  have hFbound : F-E<1/76 := lt_trans hFgap hsmallB
  have hGbound : G-F<3/76 := lt_trans hGgap hsmallC
  have hHbound : H-G<1/76 := lt_trans hHgap hsmallB
  have htotal : H-E=(F-E)+(G-F)+(H-G) := by ring
  have hbound : H-E<1/19+1/76 := by
    rw [htotal]
    linarith [hFbound,hGbound,hHbound]
  have htime : H<1/3+1/19+1/76 := by linarith [hEhi,hbound]
  have hfrac : (1:ℝ)/3+1/19+1/76=91/228 := by norm_num
  have hHhi : H<91/228 := by rw [←hfrac]; exact htime
  exact b_return_at_J_forces_late_x_and_next_move hno hb hx hxlower
    hbmem hxmem hwBG hmGH hH hwxH hmHJ hJ hwBJ hHlo hHhi

#print axioms opening_gap
#print axioms actual_bcf_history_b_return_forces_late_x
end N8Review.TailFreshOutsiderRollingDec3EntryV2
