import TailKFreshReaderRollingDec3V8
import TailKCSelectedDec4V10
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! Conditional endpoint continuation for the distinct fresh-entry word
K --c--> M --b--> N --y--> P, with y clear at M and active at N.
This is not the f-selected K word used by Claude's fresh-y results.
V4 repairs the V3 kernel diagnostics (clear_from_phase at 46:8/49:8, the
unqualified V3-namespace identifier at 206:16); statements are unchanged. -/
namespace N8Review.TailFreshOutsiderYClearMActiveNDec4V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailKFreshReaderRollingDec3V8
open N8Review.TailThirdHandover
open N8Review.ComparableTailFirstMoves

private theorem ratio_product {a b z : ℝ} (hb : b ≠ 0) :
    (a/b)*(b*z)=a*z := by
  field_simp [hb]

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by rw [nextOpening_eq hN]; field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

private theorem scaled_gap {a b U V r : ℝ} (hb : 0<b) (hUV : U<V)
    (hratio : a/b<r) (hr : 0<r) (hgap : b*(V-U)<1/4) :
    a*(V-U)<r/4 := by
  have hpos : 0<b*(V-U) := mul_pos hb (sub_pos.mpr hUV)
  have hp1 := mul_lt_mul_of_pos_right hratio hpos
  have hp2 := mul_lt_mul_of_pos_left hgap hr
  have hmul : (a/b)*(b*(V-U))=a*(V-U) := ratio_product hb.ne'
  rw [hmul] at hp1
  nlinarith only [hp1,hp2]

private theorem clear_from_phase {s A B : ℝ} {n : ℤ} (hs : 0<s)
    (hAB : A<B) (hA : s*A=(n:ℝ)+1/8) (htravel : s*(B-A)<3/4) :
    ¬InWay s B := by
  apply not_inWay_iff.mpr
  apply clear_of_window n
  · have hp := mul_pos hs (sub_pos.mpr hAB)
    have hsplit : s*B=s*A+s*(B-A) := by ring
    linarith only [hp,hsplit,hA]
  · have hsplit : s*B=s*A+s*(B-A) := by ring
    linarith only [htravel,hsplit,hA]

private theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith only [hlo]) (by linarith only [hhi])
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hn
    push Not at hn
    exact hnot (fun j hj => not_inWay_iff.mp (hn j hj))
  rcases isMove_step ds P with hfix | ⟨q,hq,hwq,heq,hmax⟩
  · exact (hfix.1 j hj hwj).elim
  · exact ⟨q,hq,hwq,Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩⟩

/-- For the actual c-selected K and b-selected M word, the distinct fresh
entry y (clear at M, active and selected at N) has a high speed facet
b<3y. At P=nextOpening y N all six named readers are clear, so the actual
NoFirstClear step is a new reader. This endpoint theorem carries both actual
IsMove premises and the weak K maximum comparison, retaining ties. -/
theorem fresh_entry_high_facet_endpoint
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K M N P : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds)
    (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hcx : 7*x<3*c) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening c K))
    (hM : M=nextOpening c K) (hwbM : InWay b M)
    (hN : N=nextOpening b M) (hmMN : IsMove ds M N)
    (hyclearM : ¬InWay y M) (hyN : InWay y N)
    (hP : P=nextOpening y N) (hmNP : IsMove ds N P)
    (hy3 : b<3*y) :
    1/8<P ∧ P<7/8 ∧
      ¬InWay 1 P ∧ ¬InWay b P ∧ ¬InWay c P ∧
      ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧
        q≠1 ∧ q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠y := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hy : 0<y := by linarith [hmin y hymem]
  have hxlower : 1≤x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hKM : K<M := by rw [hM]; exact lt_nextOpening hc hcK
  have hMN : M<N := by rw [hN]; exact lt_nextOpening hb hwbM
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hyN
  have hgapbJK := opening_gap hb hwBJ
  have hgapcKM := opening_gap hc hcK
  have hgapbMN := opening_gap hb hwbM
  have hgapyNP := opening_gap hy hyN
  have hbJK : b*(K-J)<1/4 := by rw [hK]; exact hgapbJK.2
  have hcKM : c*(M-K)<1/4 := by rw [hM]; exact hgapcKM.2
  have hbMN : b*(N-M)<1/4 := by rw [hN]; exact hgapbMN.2
  have hyNP : y*(P-N)<1/4 := by rw [hP]; exact hgapyNP.2
  have hcLarge : (7:ℝ)/3<c := by nlinarith only [hcx,hxlower]
  have hcSmall : (1/4:ℝ)/c<3/28 := (div_lt_iff₀ hc).2 (by nlinarith only [hcLarge])
  have hcMKtime : M-K<3/28 := by
    have hdiv : M-K<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hcKM)
    exact lt_trans hdiv hcSmall
  have hbMNtime : N-M<1/76 := by
    have hsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith only [hb19])
    have hdiv : N-M<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbMN)
    exact lt_trans hdiv hsmall
  have hMbound : M<2869/4332+3/28 := by
    have hsum : M=K+(M-K) := by ring
    linarith only [hKbounds.2,hcMKtime,hsum]
  have hNbound : N<1249/1596 := by
    have hsum : (2869:ℝ)/4332+3/28+1/76=1249/1596 := by norm_num
    have htime : N=M+(N-M) := by ring
    linarith only [hMbound,hbMNtime,hsum,htime]
  have hyLarge : (19:ℝ)/3<y := by nlinarith only [hb19,hy3]
  have hyGapSmall : (1/4:ℝ)/y<3/76 := (div_lt_iff₀ hy).2 (by nlinarith only [hyLarge])
  have hPtime : P-N<3/76 := by
    have hdiv : P-N<(1/4:ℝ)/y := (lt_div_iff₀ hy).2 (by simpa only [mul_comm] using hyNP)
    exact lt_trans hdiv hyGapSmall
  have hPbound : P<328/399 := by
    have hsum : (1249:ℝ)/1596+3/76=328/399 := by norm_num
    have htime : P=N+(P-N) := by ring
    linarith only [hNbound,hPtime,hsum,htime]
  have hPhi : P<7/8 := by
    have hh : (328:ℝ)/399<7/8 := by norm_num
    exact lt_trans hPbound hh
  have hPlo : 1/8<P := by linarith only [hKbounds.1,hJK,hKM,hMN,hNP]
  have hbyRatio : b/y<3 := (div_lt_iff₀ hy).2 (by linarith only [hy3])
  have hcyRatio : c/y<1 := (div_lt_iff₀ hy).2 (by linarith only [hcb,hy3])
  have hfyRatio : f/y<3/7 := (div_lt_iff₀ hy).2 (by nlinarith only [hfc,hcb,hy3])
  have hxyRatio : x/y<1 := (div_lt_iff₀ hy).2 (by nlinarith only [hxb,hy3])
  have hbPN : b*(P-N)<3/4 := by
    have h := scaled_gap (a:=b) (b:=y) hy hNP hbyRatio (by norm_num) hyNP
    norm_num at h
    exact h
  have hcNM : c*(N-M)<1/12 := by
    have h := scaled_gap hb hMN (show c/b<1/3 by exact (div_lt_iff₀ hb).2 (by linarith only [hcb])) (by norm_num) hbMN
    norm_num at h
    exact h
  have hcNP : c*(P-N)<1/4 := by
    have h := scaled_gap (a:=c) (b:=y) hy hNP hcyRatio (by norm_num) hyNP
    norm_num at h
    exact h
  have hfRatioB : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith only [hfc,hcb])
  have hfRatioC : f/c<3/7 := (div_lt_iff₀ hc).2 (by linarith only [hfc])
  have hxRatioB : x/b<1/3 := (div_lt_iff₀ hb).2 (by linarith only [hxb])
  have hxRatioC : x/c<3/7 := (div_lt_iff₀ hc).2 (by linarith only [hcx])
  have hfMN : f*(N-M)<1/28 := by
    have h := scaled_gap (a:=f) (b:=b) hb hMN hfRatioB (by norm_num) hbMN
    norm_num at h
    exact h
  have hfKM : f*(M-K)<3/28 := by
    have h := scaled_gap (a:=f) (b:=c) hc hKM hfRatioC (by norm_num) hcKM
    norm_num at h
    exact h
  have hfNP : f*(P-N)<3/28 := by
    have h := scaled_gap (a:=f) (b:=y) hy hNP hfyRatio (by norm_num) hyNP
    norm_num at h
    exact h
  have hxJK : x*(K-J)<1/12 := by
    have h := scaled_gap (a:=x) (b:=b) hb hJK hxRatioB (by norm_num) hbJK
    norm_num at h
    exact h
  have hxKM : x*(M-K)<3/28 := by
    have h := scaled_gap (a:=x) (b:=c) hc hKM hxRatioC (by norm_num) hcKM
    norm_num at h
    exact h
  have hxMN : x*(N-M)<1/12 := by
    have h := scaled_gap (a:=x) (b:=b) hb hMN hxRatioB (by norm_num) hbMN
    norm_num at h
    exact h
  have hxNP : x*(P-N)<1/4 := by
    have h := scaled_gap (a:=x) (b:=y) hy hNP hxyRatio (by norm_num) hyNP
    norm_num at h
    exact h
  obtain ⟨NB,hNB⟩ := exists_near_int hwbM
  have hbNphase : b*N=(NB:ℝ)+1/8 := by rw [hN,nextOpening_eq hNB]; field_simp [hb.ne']
  have hbclearP : ¬InWay b P := by
    apply clear_from_phase hb hNP hbNphase
    have hsum : b*(P-N)<3/4 := hbPN
    exact hsum
  obtain ⟨NC,hNC⟩ := exists_near_int hcK
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM,nextOpening_eq hNC]; field_simp [hc.ne']
  have hcclearP : ¬InWay c P := by
    apply clear_from_phase hc (lt_trans hMN hNP) hcMphase
    have hsum : c*(P-M)=c*(N-M)+c*(P-N) := by ring
    rw [hsum]
    linarith only [hcNM,hcNP]
  -- Actual maximum over ACTIVE readers at the c-selected K step (paid,
  -- TailKFreshReaderRollingDec3V3, line 70); f's own opening is no later
  -- than c's actual opening M. Fully qualified: that namespace is not opened.
  have hmaxK := N8Review.TailKFreshReaderRollingDec3V3.actual_K_max_compares_active_readers
    hmK (q:=c) (c:=c) (f:=f) hcmem hcK hcmem hcK hfmem hfK
  let L := nextOpening f K
  have hKL : K<L := by dsimp [L]; exact lt_nextOpening hf hfK
  have hLM : L≤M := by
    calc
      L≤nextOpening c K := hmaxK.2
      _=M := hM.symm
  obtain ⟨NF,hNF⟩ := exists_near_int hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by
    show f*nextOpening f K=(NF:ℝ)+1/8
    rw [nextOpening_eq hNF]
    field_simp [hf.ne']
  have hfLM : f*(M-L)<3/28 := by
    have hLt : M-L≤M-K := by linarith only [hKL]
    have hmul : f*(M-L)≤f*(M-K) := mul_le_mul_of_nonneg_left hLt hf.le
    exact lt_of_le_of_lt hmul hfKM
  have hfclearP : ¬InWay f P := by
    have htime : L<P := lt_of_le_of_lt hLM (lt_trans hMN hNP)
    have hsum : f*(P-L)=f*(M-L)+f*(N-M)+f*(P-N) := by ring
    apply clear_from_phase hf htime hfLphase
    linarith only [hsum,hfLM,hfMN,hfNP]
  obtain ⟨NX,hNX⟩ := exists_near_int hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ,nextOpening_eq hNX]; field_simp [hx.ne']
  have hxclearP : ¬InWay x P := by
    have hJP : J<P := lt_trans hJK (lt_trans hKM (lt_trans hMN hNP))
    have hsum : x*(P-J)=x*(K-J)+x*(M-K)+x*(N-M)+x*(P-N) := by ring
    apply clear_from_phase hx hJP hxJphase
    linarith only [hsum,hxJK,hxKM,hxMN,hxNP]
  have hyclearP : ¬InWay y P := by rw [hP]; exact not_inWay_at_nextOpening hy
  have h1clearP : ¬InWay 1 P := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num; linarith only [hPlo]
    · norm_num; linarith only [hPhi]
  obtain ⟨q,hq,hwq,hmq⟩ := actual_step_at_no_first_clear hno hPlo hPhi
  have hq1 : q≠1 := by intro he; subst q; exact h1clearP hwq
  have hqb : q≠b := by intro he; subst q; exact hbclearP hwq
  have hqc : q≠c := by intro he; subst q; exact hcclearP hwq
  have hqf : q≠f := by intro he; subst q; exact hfclearP hwq
  have hqx : q≠x := by intro he; subst q; exact hxclearP hwq
  have hqy : q≠y := by intro he; subst q; exact hyclearP hwq
  exact ⟨hPlo,hPhi,h1clearP,hbclearP,hcclearP,hfclearP,hxclearP,hyclearP,
    q,hq,hwq,hmq,hq1,hqb,hqc,hqf,hqx,hqy⟩

#print axioms opening_gap
#print axioms ratio_product
#print axioms scaled_gap
#print axioms clear_from_phase
#print axioms actual_step_at_no_first_clear
#print axioms fresh_entry_high_facet_endpoint
end N8Review.TailFreshOutsiderYClearMActiveNDec4V4
