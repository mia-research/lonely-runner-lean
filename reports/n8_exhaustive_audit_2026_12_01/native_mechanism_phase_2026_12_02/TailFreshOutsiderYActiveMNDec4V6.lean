import TailKFreshReaderRollingDec3V8
import TailKCSelectedDec4V10
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! Actual local continuation at an outsider y selected at N, in the slice
where y was already active at M. It uses the recorded K maximum and the
actual opening phases from J,K,M,N; no uniform core-clearance premise is
supplied. The y-clear-at-M fresh-entry slice is separate. -/
namespace N8Review.TailFreshOutsiderYActiveMNDec4V6
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V8
open N8Review.TailThirdHandover
open N8Review.ComparableTailFirstMoves

private theorem ratio_product {a b z : ℝ} (hb : b ≠ 0) :
    (a/b)*(b*z)=a*z := by
  field_simp [hb]

private theorem scaled_gap {a b U V r : ℝ} (hb : 0<b) (hUV : U<V)
    (hratio : a/b<r) (hr : 0<r) (hgap : b*(V-U)<1/4) :
    a*(V-U)<r/4 := by
  have hpos : 0<b*(V-U) := mul_pos hb (sub_pos.mpr hUV)
  have hp1 := mul_lt_mul_of_pos_right hratio hpos
  have hp2 := mul_lt_mul_of_pos_left hgap hr
  have hmul : (a/b)*(b*(V-U))=a*(V-U) := ratio_product hb.ne'
  rw [hmul] at hp1
  nlinarith only [hp1,hp2]

private theorem phase_at_next_opening {s U : ℝ} {N : ℤ} (hs : 0<s)
    (hN : |s*U-(N:ℝ)|<1/8) :
    s*(nextOpening s U)=(N:ℝ)+1/8 := by
  rw [nextOpening_eq hN]
  field_simp [hs.ne']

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
    linarith only [habs.1]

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

/-- With actual K→M(c)→N(b)→P(y) maxima and y active at M,N, the paid
returned-second law forces 3b<y. The full incoming J→K→M→N phases then keep
1,b,c,f,x,y clear at P, so NoFirstClear forces a reader outside that six. -/
theorem active_y_at_MN_forces_new_at_P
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
    (hyM : InWay y M) (hyN : InWay y N)
    (hP : P=nextOpening y N) (hmNP : IsMove ds N P) :
    3*b<y ∧ 1/8<P ∧ P<7/8 ∧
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
  have hmMN' : IsMove ds M (nextOpening b M) := by simpa only [hN] using hmMN
  have hyN' : InWay y (nextOpening b M) := by simpa only [hN] using hyN
  have hret := returned_second_excludes_first hb hy hymem hwbM hyM hmMN' hyN'
  have h3by : 3*b<y := hret.1
  have hgapbJK := opening_gap hb hwBJ
  have hgapcKM := opening_gap hc hcK
  have hgapbMN := opening_gap hb hwbM
  have hgapyNP := opening_gap hy hyN
  have hbJK : b*(K-J)<1/4 := by rw [hK]; exact hgapbJK.2
  have hcKM : c*(M-K)<1/4 := by rw [hM]; exact hgapcKM.2
  have hbMN : b*(N-M)<1/4 := by rw [hN]; exact hgapbMN.2
  have hyNP : y*(P-N)<1/4 := by rw [hP]; exact hgapyNP.2
  have hcBig : (7:ℝ)/3<c := by nlinarith only [hcx,hxlower]
  have hcSmall : (1/4:ℝ)/c<3/28 := (div_lt_iff₀ hc).2 (by nlinarith only [hcBig])
  have hcMKtime : M-K<3/28 := by
    have hdiv : M-K<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hcKM)
    exact lt_trans hdiv hcSmall
  have hbMNtime : N-M<1/76 := by
    have hsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith only [hb19])
    have hdiv : N-M<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbMN)
    exact lt_trans hdiv hsmall
  have hMbound : M<2869/4332+3/28 := by
    have hsumKM : M=K+(M-K) := by ring
    linarith only [hKbounds.2,hcMKtime,hsumKM]
  have hNbound : N<1249/1596 := by
    have hsum : (2869:ℝ)/4332+3/28+1/76=1249/1596 := by norm_num
    have hsumMN : N=M+(N-M) := by ring
    linarith only [hMbound,hbMNtime,hsum,hsumMN]
  have hbyRatio : b/y<1/3 := (div_lt_iff₀ hy).2 (by linarith only [h3by])
  have hbNP : b*(P-N)<1/12 := by
    have h := scaled_gap (a:=b) (b:=y) hy hNP hbyRatio (by norm_num) hyNP
    norm_num at h
    exact h
  have hPbound : P<314/399 := by
    have hsmall : (1:ℝ)/(12*b)<1/228 := by
      have hbne : (12*b:ℝ)≠0 := ne_of_gt (by positivity)
      field_simp [hbne] <;> nlinarith only [hb19]
    have htime : P-N<(1:ℝ)/(12*b) := by
      have hdiv : P-N<(1/4:ℝ)/y := (lt_div_iff₀ hy).2 (by simpa only [mul_comm] using hyNP)
      have hylarge : (1/4:ℝ)/y<(1:ℝ)/(12*b) := by
        have hyne : y≠0 := ne_of_gt hy
        have hbne : (12*b:ℝ)≠0 := ne_of_gt (by positivity)
        field_simp [hyne,hbne] <;> nlinarith only [h3by]
      exact lt_trans hdiv hylarge
    have hsum : (1249:ℝ)/1596+1/228=314/399 := by norm_num
    have hsumNP : P=N+(P-N) := by ring
    linarith only [hNbound,htime,hsmall,hsum,hsumNP]
  have hPlo : 1/8<P := by linarith only [hKbounds.1,hKM,hMN,hNP]
  have hPhi : P<7/8 := by
    have hh : (314:ℝ)/399<7/8 := by norm_num
    exact lt_trans hPbound hh
  have hcratio : c/b<1/3 := (div_lt_iff₀ hb).2 (by linarith only [hcb])
  have hfratioB : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith only [hfc,hcb])
  have hfratioC : f/c<3/7 := (div_lt_iff₀ hc).2 (by linarith only [hfc])
  have hxratioB : x/b<1/3 := (div_lt_iff₀ hb).2 (by linarith only [hxb])
  have hxratioC : x/c<3/7 := (div_lt_iff₀ hc).2 (by linarith only [hcx])
  have hcRatioY : c/y<1/9 := (div_lt_iff₀ hy).2 (by nlinarith only [hcb,h3by])
  have hfRatioY : f/y<1/21 := (div_lt_iff₀ hy).2 (by nlinarith only [hfc,hcb,h3by])
  have hxRatioY : x/y<1/9 := (div_lt_iff₀ hy).2 (by nlinarith only [hxb,h3by])
  have hbRatioY : b/y<1/3 := hbyRatio
  have hbcNP : c*(P-N)<1/36 := by
    have h := scaled_gap (a:=c) (b:=y) hy hNP hcRatioY (by norm_num) hyNP
    norm_num at h
    exact h
  have hbfNP : f*(P-N)<1/84 := by
    have h := scaled_gap (a:=f) (b:=y) hy hNP hfRatioY (by norm_num) hyNP
    norm_num at h
    exact h
  have hbxNP : x*(P-N)<1/36 := by
    have h := scaled_gap (a:=x) (b:=y) hy hNP hxRatioY (by norm_num) hyNP
    norm_num at h
    exact h
  have hbcNM : c*(N-M)<1/12 := by
    have h := scaled_gap hb hMN hcratio (by norm_num) hbMN
    norm_num at h
    exact h
  have hbfNM : f*(N-M)<1/28 := by
    have h := scaled_gap hb hMN hfratioB (by norm_num) hbMN
    norm_num at h
    exact h
  have hbxJK : x*(K-J)<1/12 := by
    have h := scaled_gap hb hJK hxratioB (by norm_num) hbJK
    norm_num at h
    exact h
  have hbxKM : x*(M-K)<3/28 := by
    have h := scaled_gap hc hKM hxratioC (by norm_num) hcKM
    norm_num at h
    exact h
  obtain ⟨NB,hNB⟩ := exists_near_int hwbM
  have hbNphase : b*N=(NB:ℝ)+1/8 := by rw [hN]; exact phase_at_next_opening hb hNB
  have hbPphase : b*P=(NB:ℝ)+1/8+b*(P-N) := by
    calc b*P=b*N+b*(P-N) := by ring
      _=(NB:ℝ)+1/8+b*(P-N) := by rw [hbNphase]
  have hbclearP : ¬InWay b P := by
    apply not_inWay_iff.mpr
    apply clear_of_window NB
    · push_cast
      have hpos := mul_pos hb (sub_pos.mpr hNP)
      linarith [hbPphase]
    · push_cast
      have hupper : (1:ℝ)/8+1/12<3/4 := by norm_num
      linarith only [hbPphase,hbNP,hupper]
  obtain ⟨NC,hNC⟩ := exists_near_int hcK
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM]; exact phase_at_next_opening hc hNC
  have hcPphase : c*P=(NC:ℝ)+1/8+c*(N-M)+c*(P-N) := by
    calc c*P=c*M+c*(N-M)+c*(P-N) := by ring
      _=(NC:ℝ)+1/8+c*(N-M)+c*(P-N) := by rw [hcMphase]
  have hcclearP : ¬InWay c P := by
    apply not_inWay_iff.mpr
    apply clear_of_window NC
    · push_cast
      have hMP : M<P := lt_trans hMN hNP
      have hpos := mul_pos hc (sub_pos.mpr hMP)
      linarith [hcPphase]
    · push_cast
      have hupper : (1:ℝ)/8+1/9<3/4 := by norm_num
      linarith only [hcPphase,hbcNM,hbcNP,hupper]
  let L := nextOpening f K
  have hmaxK := actual_K_max_compares_active_readers hmK
    (q:=c) (c:=c) (f:=f) hcmem hcK hcmem hcK hfmem hfK
  have hLM : L≤M := by dsimp [L]; simpa only [hM] using hmaxK.2
  have hKL : K<L := by dsimp [L]; exact lt_nextOpening hf hfK
  obtain ⟨NF,hNF⟩ := exists_near_int hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by dsimp [L]; exact phase_at_next_opening hf hNF
  have hfKM : f*(M-K)<3/28 := by
    have h := scaled_gap hc hKM hfratioC (by norm_num) hcKM
    norm_num at h
    exact h
  have hfML : f*(M-L)<3/28 := by
    have hle : 0≤M-L := sub_nonneg.mpr hLM
    have hLt : M-L≤M-K := by dsimp [L]; linarith [hKL]
    have hmul := mul_le_mul_of_nonneg_left hLt hf.le
    exact lt_of_le_of_lt hmul hfKM
  have hfPphase : f*P=(NF:ℝ)+1/8+f*(M-L)+f*(N-M)+f*(P-N) := by
    calc f*P=f*L+f*(M-L)+f*(N-M)+f*(P-N) := by dsimp [L]; ring
      _=(NF:ℝ)+1/8+f*(M-L)+f*(N-M)+f*(P-N) := by rw [hfLphase]
  have hfclearP : ¬InWay f P := by
    apply not_inWay_iff.mpr
    apply clear_of_window NF
    · push_cast
      have hpos := mul_pos hf (sub_pos.mpr (lt_of_le_of_lt hLM (lt_trans hMN hNP)))
      linarith [hfPphase]
    · push_cast
      have hupper : (1:ℝ)/8+13/84<3/4 := by norm_num
      linarith only [hfPphase,hfML,hbfNM,hbfNP,hupper]
  obtain ⟨NX,hNX⟩ := exists_near_int hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ,nextOpening_eq hNX]; field_simp [hx.ne']
  have hxPphase : x*P=(NX:ℝ)+1/8+x*(K-J)+x*(M-K)+x*(N-M)+x*(P-N) := by
    have hsum : P-J=(K-J)+(M-K)+(N-M)+(P-N) := by ring
    calc x*P=x*J+x*(P-J) := by ring
      _=(NX:ℝ)+1/8+x*(K-J)+x*(M-K)+x*(N-M)+x*(P-N) := by rw [hxJphase,hsum]; ring
  have hbxNM : x*(N-M)<1/12 := by
    have h := scaled_gap hb hMN hxratioB (by norm_num) hbMN
    norm_num at h
    exact h
  have hxclearP : ¬InWay x P := by
    apply not_inWay_iff.mpr
    apply clear_of_window NX
    · push_cast
      have hpos := mul_pos hx (sub_pos.mpr (lt_trans hJK (lt_trans hKM (lt_trans hMN hNP))))
      linarith [hxPphase]
    · push_cast
      have hupper : (1:ℝ)/8+19/63<3/4 := by norm_num
      linarith only [hxPphase,hbxJK,hbxKM,hbxNM,hbxNP,hupper]
  have h1clearP : ¬InWay 1 P := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num; linarith only [hPlo]
    · norm_num; linarith only [hPhi]
  have hyclearP : ¬InWay y P := by
    rw [hP]
    exact not_inWay_at_nextOpening hy
  obtain ⟨q,hq,hwq,hmq⟩ := actual_step_at_no_first_clear hno hPlo hPhi
  have hq1 : q≠1 := by intro he; subst q; exact h1clearP hwq
  have hqb : q≠b := by intro he; subst q; exact hbclearP hwq
  have hqc : q≠c := by intro he; subst q; exact hcclearP hwq
  have hqf : q≠f := by intro he; subst q; exact hfclearP hwq
  have hqx : q≠x := by intro he; subst q; exact hxclearP hwq
  have hqy : q≠y := by intro he; subst q; exact hyclearP hwq
  exact ⟨h3by,hPlo,hPhi,h1clearP,hbclearP,hcclearP,hfclearP,hxclearP,hyclearP,
    q,hq,hwq,hmq,hq1,hqb,hqc,hqf,hqx,hqy⟩

#print axioms ratio_product
#print axioms scaled_gap
#print axioms phase_at_next_opening
#print axioms opening_gap
#print axioms actual_step_at_no_first_clear
#print axioms active_y_at_MN_forces_new_at_P
end N8Review.TailFreshOutsiderYActiveMNDec4V6
