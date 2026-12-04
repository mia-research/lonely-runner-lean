import TailKFreshReaderRollingDec3V3

set_option maxHeartbeats 800000

/-! Apply the exact return-speed separation to the saved b,c,b,f,b,c,b,x
opening history. All local travel estimates are derived from those actual
opening identities and the already proved ratios. -/
namespace N8Review.TailKFreshReaderRollingDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailKFreshReaderRollingDec3V3

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

private theorem scaled_gap {a b r U V : ℝ} (hb : 0<b) (hUV : U<V)
    (hratio : a/b<r) (hr : 0<r) (hgap : b*(V-U)<1/4) :
    a*(V-U)<r/4 := by
  have hbdpos : 0<b*(V-U) := mul_pos hb (sub_pos.mpr hUV)
  have hp1 := mul_lt_mul_of_pos_right hratio hbdpos
  have hp2 := mul_lt_mul_of_pos_left hgap hr
  have hmul : (a/b)*(b*(V-U))=a*(V-U) := by field_simp [hb.ne'] <;> ring
  rw [hmul] at hp1
  nlinarith

/-- Full actual history to a fresh c/f return at K. It derives that both
readers are clear at H and that their later returns force the indicated
speed comparisons with x. The premises name the actual own-opening and
maximum-selected endpoints; no core-clear/profile assumption is supplied. -/
theorem actual_history_fresh_returns_separate_from_x
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x D E F G H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hcb : 3*c<b) (hfc : 7*f<3*c) (hxb : 3*x<b)
    (hwfD : InWay f D) (hE : E=nextOpening f D) (hmDE : IsMove ds D E)
    (hwBE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwCF : InWay c F) (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) (hK : K=nextOpening b J) (hmJK : IsMove ds J K)
    (hcK : InWay c K) (hfK : InWay f K) :
    ¬InWay c H ∧ ¬InWay f H ∧ 7*x<3*c ∧ 15*x<7*f := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwBE
  have hFG : F<G := by rw [hG]; exact lt_nextOpening hc hwCF
  have hGH : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
  have hHJ : H<J := by rw [hJ]; exact lt_nextOpening hx hwxH
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hEG : E<G := hEF.trans hFG
  have hEH : E<H := hEG.trans hGH
  obtain ⟨Nc,hNc⟩ := exists_near_int hwCF
  obtain ⟨Nf,hNf⟩ := exists_near_int hwfD
  have hcGphase : c*G=(Nc:ℝ)+1/8 := by rw [hG,nextOpening_eq hNc]; field_simp
  have hfEphase : f*E=(Nf:ℝ)+1/8 := by rw [hE,nextOpening_eq hNf]; field_simp
  have hGapBE := opening_gap hb hwBE
  have hGapCF := opening_gap hc hwCF
  have hGapBG := opening_gap hb hwBG
  have hGapBJ := opening_gap hb hwBJ
  have hGapxH := opening_gap hx hwxH
  have hcOverB : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
  have hfOverB : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfc,hcb])
  have hfOverC : f/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [hfc])
  have hbEF : b*(F-E)<1/4 := by rw [hF]; exact hGapBE.2
  have hcFG : c*(G-F)<1/4 := by rw [hG]; exact hGapCF.2
  have hbGH : b*(H-G)<1/4 := by rw [hH]; exact hGapBG.2
  have hbJK : b*(K-J)<1/4 := by rw [hK]; exact hGapBJ.2
  have hcGapGH : c*(H-G)<1/12 := by
    have hh : c*(H-G)<(1/3:ℝ)/4 := scaled_gap hb hGH hcOverB (by norm_num) hbGH
    norm_num at hh
    exact hh
  have hfGapEF : f*(F-E)<1/28 := by
    have hh : f*(F-E)<(1/7:ℝ)/4 := scaled_gap hb hEF hfOverB (by norm_num) hbEF
    norm_num at hh
    exact hh
  have hfGapFG : f*(G-F)<3/28 := by
    have hh : f*(G-F)<(3/7:ℝ)/4 := scaled_gap hc hFG hfOverC (by norm_num) hcFG
    norm_num at hh
    exact hh
  have hfGapGH : f*(H-G)<1/28 := by
    have hh : f*(H-G)<(1/7:ℝ)/4 := scaled_gap hb hGH hfOverB (by norm_num) hbGH
    norm_num at hh
    exact hh
  have hcGapJK : c*(K-J)<1/12 := by
    have hh : c*(K-J)<(1/3:ℝ)/4 := scaled_gap hb hJK hcOverB (by norm_num) hbJK
    norm_num at hh
    exact hh
  have hfGapJK : f*(K-J)<1/28 := by
    have hh : f*(K-J)<(1/7:ℝ)/4 := scaled_gap hb hJK hfOverB (by norm_num) hbJK
    norm_num at hh
    exact hh
  have hfGapEH : f*(H-E)<5/28 := by
    have hsum : H-E=(F-E)+(G-F)+(H-G) := by ring
    rw [hsum]
    linarith [hfGapEF,hfGapFG,hfGapGH]
  have hcHphase : c*H=(Nc:ℝ)+1/8+c*(H-G) := by nlinarith [hcGphase]
  have hcHlo : (Nc:ℝ)+1/8≤c*H := by
    have hpos := mul_pos hc (sub_pos.mpr hGH)
    linarith [hcHphase]
  have hcHhi : c*H<(Nc:ℝ)+5/24 := by linarith [hcHphase,hcGapGH]
  have hcHclear : ¬InWay c H := by
    apply not_inWay_iff.mpr
    apply clear_of_window Nc hcHlo
    linarith [hcHhi]
  have hfHphase : f*H=(Nf:ℝ)+1/8+f*(H-E) := by nlinarith [hfEphase]
  have hfHlo : (Nf:ℝ)+1/8≤f*H := by
    have hpos := mul_pos hf (sub_pos.mpr hEH)
    linarith [hfHphase]
  have hfHhi : f*H<(Nf:ℝ)+17/56 := by linarith [hfHphase,hfGapEH]
  have hfHclear : ¬InWay f H := by
    apply not_inWay_iff.mpr
    apply clear_of_window Nf hfHlo
    linarith [hfHhi]
  have hxGapHJ : x*(J-H)<1/4 := by rw [hJ]; exact hGapxH.2
  have hseparate := actual_fresh_return_speed_separation hc hf hx hEH hGH hHJ hJK
    hcGphase hfEphase hcGapGH hfGapEH hcGapJK hfGapJK hxGapHJ hcK hfK
  exact ⟨hcHclear,hfHclear,hseparate.1,hseparate.2⟩

#print axioms opening_gap
#print axioms scaled_gap
#print axioms actual_history_fresh_returns_separate_from_x
end N8Review.TailKFreshReaderRollingDec3V4
