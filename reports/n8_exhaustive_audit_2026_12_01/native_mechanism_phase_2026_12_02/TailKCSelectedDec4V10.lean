import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-! Continue the actual both-fresh K branch when c is selected. At its actual
opening M, the selector is either already outside {b,c,f,x,1}, or b. In the
b case, a second actual opening N clears all five named readers and forces a
new outsider. -/
namespace N8Review.TailKCSelectedDec4V10
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V8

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
    nlinarith [habs.1]

private theorem ratio_product {a b z : ℝ} (hb : b ≠ 0) :
    (a/b)*(b*z)=a*z := by
  field_simp [hb] <;> ring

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

/-- Actual c-selected K continuation from the preceding fresh-pair prefix.
Inputs are the recorded K selector and its actual history ratios; all later
openings and clearances are derived here. The result is an outsider at M, or,
if b is selected there, an outsider at N=nextOpening b M. -/
theorem c_selected_K_forces_outsider_by_b_return
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hcx : 7*x<3*c) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening c K)) :
    (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠b ∧
       q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
    (∃ M N q, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ q=b ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       ∃ r∈ds, InWay r N ∧ IsMove ds N (nextOpening r N) ∧
         r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x) := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hxlower : 1≤x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hgapB := opening_gap hb hwBJ
  have hBKprod : b*(K-J)<1/4 := by rw [hK]; exact hgapB.2
  have hxbRatio : x/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hxb])
  have hxbpos : 0<b*(K-J) := mul_pos hb (sub_pos.mpr hJK)
  have hp1 := mul_lt_mul_of_pos_right hxbRatio hxbpos
  have hp2 : (1/3:ℝ)*(b*(K-J))<1/12 := by
    have hh := mul_lt_mul_of_pos_left hBKprod (by norm_num : (0:ℝ)<1/3)
    nlinarith
  have hmulx : (x/b)*(b*(K-J))=x*(K-J) := ratio_product hb.ne'
  have hxgapJK : x*(K-J)<1/12 := by rw [hmulx] at hp1; nlinarith [hp1,hp2]
  obtain ⟨NX,hNX⟩ := exists_near_int hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by
    rw [hJ,nextOpening_eq hNX]
    field_simp
  have hMout := c_selected_fresh_pair_forces_next_move (b:=b) hno hxlower hJK
    hKbounds.1 hKbounds.2 hc hf hx hcmem hfmem hfc hcx hxJphase hxgapJK
    hcK hfK hmK
  rcases hMout with ⟨M,hM,hMlo,hMhi,hcMclear,hfMclear,hxMclear,h1Mclear,
    q,hq,hwq,hmq,hqc,hqf,hqx,hq1⟩
  by_cases hqb : q=b
  · subst q
    let N := nextOpening b M
    have hMN : M<N := by dsimp [N]; exact lt_nextOpening hb hwq
    have hbclearN : ¬InWay b N := by dsimp [N]; exact not_inWay_at_nextOpening hb
    have hgapcK := opening_gap hc hcK
    have hcBig : (7:ℝ)/3<c := by nlinarith [hcx,hxlower]
    have hcsmall : (1/4:ℝ)/c<3/28 := (div_lt_iff₀ hc).2 (by nlinarith [hcBig])
    have hcprodMK : c*(M-K)<1/4 := by rw [hM]; exact hgapcK.2
    have hcgapMK : M-K<(3:ℝ)/28 := by
      have hh : M-K<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hcprodMK)
      exact lt_trans hh hcsmall
    have hMbound : M<2869/4332+3/28 := by linarith [hKbounds.2,hcgapMK]
    have hgapBN := opening_gap hb hwq
    have hbprodMN : b*(N-M)<1/4 := by dsimp [N]; exact hgapBN.2
    have hbsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
    have hNgap : N-M<(1/76:ℝ) := by
      have hh : N-M<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbprodMN)
      exact lt_trans hh hbsmall
    have hNhi : N<7/8 := by
      have hsum : (2869:ℝ)/4332+3/28+1/76<7/8 := by norm_num
      linarith [hMbound,hNgap,hsum]
    have hNlo : 1/8<N := by linarith [hMlo,hMN]
    have hmoveMN : IsMove ds M N := by simpa [N] using hmq
    have hcratio : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
    have hcfRatio : f/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [hfc])
    have hfbRatio : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfc,hcb])
    have hxbRatio' : x/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hxb])
    have hxcRatio : x/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [hcx])
    have hcprodMN : c*(N-M)<1/12 := by
      have hpos := mul_pos hb (sub_pos.mpr hMN)
      have hp := mul_lt_mul_of_pos_right hcratio hpos
      have htop : (1/3:ℝ)*(b*(N-M))<1/12 := by
        have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/3)
        nlinarith only [hh]
      have hm : (c/b)*(b*(N-M))=c*(N-M) := ratio_product hb.ne'
      rw [hm] at hp
      nlinarith only [hp, htop]
    obtain ⟨NC,hNC⟩ := exists_near_int hcK
    have hcMphase : c*M=(NC:ℝ)+1/8 := by
      rw [hM,nextOpening_eq hNC]
      field_simp
    have hcNphase : c*N=(NC:ℝ)+1/8+c*(N-M) := by nlinarith [hcMphase]
    have hcNclear : ¬InWay c N := by
      apply not_inWay_iff.mpr
      apply clear_of_window NC
      · push_cast
        have hp := mul_pos hc (sub_pos.mpr hMN)
        linarith [hcNphase]
      · push_cast
        have hmargin : (1:ℝ)/8+c*(N-M)<3/4 := by
          have hconst : (1:ℝ)/8+1/12<3/4 := by norm_num
          linarith only [hcprodMN,hconst]
        rw [hcNphase]
        linarith only [hmargin]
    have hfKopenmax := actual_K_max_compares_active_readers hmK
      (q:=c) (c:=c) (f:=f) hcmem hcK hcmem hcK hfmem hfK
    let L := nextOpening f K
    have hKL : K<L := by dsimp [L]; exact lt_nextOpening hf hfK
    have hLM : L≤M := by
      calc
        L≤nextOpening c K := hfKopenmax.2
        _=M := hM.symm
    have hKM : K<M := lt_of_lt_of_le hKL hLM
    have hLN : L<N := lt_of_le_of_lt hLM hMN
    have hJN : J<N := lt_trans hJK (lt_trans hKM hMN)
    obtain ⟨NF,hNF⟩ := exists_near_int hfK
    have hfLphase : f*L=(NF:ℝ)+1/8 := by
      dsimp [L]
      exact phase_at_next_opening hf hNF
    have hfsmallM : f*(M-K)<3/28 := by
      have hcMK : 0<c*(M-K) := mul_pos hc (sub_pos.mpr hKM)
      have hp := mul_lt_mul_of_pos_right hcfRatio hcMK
      have hbase : (3/7:ℝ)*(c*(M-K))<3/28 := by
        have hh := mul_lt_mul_of_pos_left hcprodMK (by norm_num : (0:ℝ)<3/7)
        nlinarith only [hh]
      have hm : (f/c)*(c*(M-K))=f*(M-K) := ratio_product hc.ne'
      rw [hm] at hp
      nlinarith only [hp, hbase]
    have hfLMgap : f*(M-L)<3/28 := by
      have hle : 0≤M-L := sub_nonneg.mpr hLM
      have hlt : M-L≤M-K := by linarith [hKL]
      have hm : f*(M-L)≤f*(M-K) := mul_le_mul_of_nonneg_left hlt hf.le
      exact lt_of_le_of_lt hm hfsmallM
    have hfprodMN : f*(N-M)<1/28 := by
      have hpos := mul_pos hb (sub_pos.mpr hMN)
      have hp := mul_lt_mul_of_pos_right hfbRatio hpos
      have htop : (1/7:ℝ)*(b*(N-M))<1/28 := by
        have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/7)
        nlinarith only [hh]
      have hm : (f/b)*(b*(N-M))=f*(N-M) := ratio_product hb.ne'
      rw [hm] at hp
      nlinarith only [hp, htop]
    have hfNphase : f*N=(NF:ℝ)+1/8+f*(M-L)+f*(N-M) := by
      have hsum : N-L=(M-L)+(N-M) := by dsimp [L]; ring
      calc
        f*N=f*L+f*(N-L) := by ring
        _=(NF:ℝ)+1/8+f*(M-L)+f*(N-M) := by rw [hfLphase,hsum]; ring
    have hfNclear : ¬InWay f N := by
      apply not_inWay_iff.mpr
      apply clear_of_window NF
      · push_cast
        have hp1 := mul_pos hf (sub_pos.mpr (lt_of_le_of_lt hLM hMN))
        linarith [hfNphase]
      · push_cast
        have hsum : (15:ℝ)/56<7/8 := by norm_num
        linarith [hfNphase,hfLMgap,hfprodMN,hsum]
    have hxJKprod : x*(K-J)<1/12 := hxgapJK
    have hxcMKprod : x*(M-K)<3/28 := by
      have hcMK : 0<c*(M-K) := mul_pos hc (sub_pos.mpr hKM)
      have hp := mul_lt_mul_of_pos_right hxcRatio hcMK
      have htop : (3/7:ℝ)*(c*(M-K))<3/28 := by
        have hh := mul_lt_mul_of_pos_left hcprodMK (by norm_num : (0:ℝ)<3/7)
        nlinarith only [hh]
      have hm : (x/c)*(c*(M-K))=x*(M-K) := ratio_product hc.ne'
      rw [hm] at hp
      nlinarith only [hp, htop]
    have hxJMprod : x*(M-J)<4/21 := by
      have hsum : M-J=(K-J)+(M-K) := by ring
      rw [hsum]
      nlinarith only [hxJKprod,hxcMKprod]
    have hxMNprod : x*(N-M)<1/12 := by
      have hpos := mul_pos hb (sub_pos.mpr hMN)
      have hp := mul_lt_mul_of_pos_right hxbRatio' hpos
      have htop : (1/3:ℝ)*(b*(N-M))<1/12 := by
        have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/3)
        nlinarith only [hh]
      have hm : (x/b)*(b*(N-M))=x*(N-M) := ratio_product hb.ne'
      rw [hm] at hp
      nlinarith only [hp, htop]
    have hxJNphase : x*N=(NX:ℝ)+1/8+x*(M-J)+x*(N-M) := by
      have hsum : N-J=(M-J)+(N-M) := by ring
      calc
        x*N=x*J+x*(N-J) := by ring
        _=(NX:ℝ)+1/8+x*(M-J)+x*(N-M) := by rw [hxJphase,hsum]; ring
    have hxNclear : ¬InWay x N := by
      apply not_inWay_iff.mpr
      apply clear_of_window NX
      · push_cast
        have hp := mul_pos hx (sub_pos.mpr hJN)
        linarith [hxJNphase]
      · push_cast
        have hsum : (23:ℝ)/84<3/4 := by norm_num
        linarith [hxJNphase,hxJMprod,hxMNprod,hsum]
    have h1Nclear : ¬InWay 1 N := by
      apply not_inWay_iff.mpr
      apply clear_of_window (0:ℤ)
      · norm_num; linarith [hNlo]
      · norm_num; linarith [hNhi]
    obtain ⟨r,hr,hwr,hmN⟩ := actual_step_at_no_first_clear hno hNlo hNhi
    have hr1 : r≠1 := by intro he; subst r; exact h1Nclear hwr
    have hrb : r≠b := by intro he; subst r; exact hbclearN hwr
    have hrc : r≠c := by intro he; subst r; exact hcNclear hwr
    have hrf : r≠f := by intro he; subst r; exact hfNclear hwr
    have hrx : r≠x := by intro he; subst r; exact hxNclear hwr
    exact Or.inr ⟨M,N,b,hM,rfl,hMlo,hMhi,rfl,hwq,hmoveMN,hNlo,hNhi,
      hbclearN,hcNclear,hfNclear,hxNclear,h1Nclear,r,hr,hwr,hmN,
      hr1,hrb,hrc,hrf,hrx⟩
  · exact Or.inl ⟨M,q,hM,hMlo,hMhi,hcMclear,hfMclear,hxMclear,h1Mclear,
      hq,hwq,hmq,hqb,hqc,hqf,hqx,hq1⟩

#print axioms ratio_product
#print axioms phase_at_next_opening
#print axioms opening_gap
#print axioms actual_step_at_no_first_clear
#print axioms c_selected_K_forces_outsider_by_b_return
end N8Review.TailKCSelectedDec4V10
