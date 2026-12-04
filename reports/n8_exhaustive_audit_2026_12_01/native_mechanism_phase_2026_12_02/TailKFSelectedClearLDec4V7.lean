import TailKFreshReaderRollingDec3V3
import TailKFreshReaderRollingDec3V5
import TailThirdHandoverV2
import TailReturningBRollingDec3V4
import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-! Continue the actual f-selected-at-K branch on the c-clear-at-L face,
where L is f's actual next opening. If b is selected at L, its next opening
c is either clear at N or lies on the exact fresh-entry face; the actual
N selector is c or an outsider. The separate 3f<c face remains explicit. -/
namespace N8Review.TailKFSelectedClearLDec4V7
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
open N8Review.TailReturningBRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V5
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

/-- Actual f-selected K branch, with its accepted event-time and speed
conditions. On c-clear at L, the actual L selector is b or a new outsider;
the b face advances to N=nextOpening b L and forces an outsider there. -/
theorem f_selected_K_clear_c_at_L_continues
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K)) :
    (∃ L : ℝ, L=nextOpening f K ∧ 1/8<L ∧ L<7/8 ∧
      ¬InWay c L ∧ ¬InWay f L ∧ ¬InWay x L ∧ ¬InWay 1 L ∧
      ((∃ q∈ds, InWay q L ∧ IsMove ds L (nextOpening q L) ∧
          q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
       (∃ N : ℝ, N=nextOpening b L ∧ InWay b L ∧ IsMove ds L N ∧
          1/8<N ∧ N<7/8 ∧
          ¬InWay b N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          (¬InWay c N ∨ ∃ n : ℤ,
            (n:ℝ)-1/8-c*(N-L)<c*L ∧ c*L≤(n:ℝ)-1/8 ∧
              |c*N-(n:ℝ)|<1/8) ∧
          ∃ r∈ds, InWay r N ∧ IsMove ds N (nextOpening r N) ∧
            (¬InWay c N → r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x) ∧
            (InWay c N → r=c ∨
              (r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x))))) ∨
    3*f<c := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hxlower : 1≤x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hKL : K<nextOpening f K := lt_nextOpening hf hfK
  have hGapBJ := opening_gap hb hwBJ
  have hBKprod : b*(K-J)<1/4 := by rw [hK]; exact hGapBJ.2
  have hxbRatio : x/b<1/3 := (div_lt_iff₀ hb).2 (by linarith only [hxb])
  have hposBJ : 0<b*(K-J) := mul_pos hb (sub_pos.mpr hJK)
  have hp1 := mul_lt_mul_of_pos_right hxbRatio hposBJ
  have hp2 : (1/3:ℝ)*(b*(K-J))<1/12 := by
    have hh := mul_lt_mul_of_pos_left hBKprod (by norm_num : (0:ℝ)<1/3)
    nlinarith only [hh]
  have hmulx : (x/b)*(b*(K-J))=x*(K-J) := ratio_product hb.ne'
  have hxGapJK : x*(K-J)<1/12 := by rw [hmulx] at hp1; nlinarith only [hp1,hp2]
  let L := nextOpening f K
  have hJL : J<L := hJK.trans hKL
  have hGapfK := opening_gap hf hfK
  have hfprodKL : f*(L-K)<1/4 := by dsimp [L]; exact hGapfK.2
  have hxfratio : x/f<(7:ℝ)/15 := (div_lt_iff₀ hf).2 (by nlinarith [hxf])
  have hxGapKL : x*(L-K)<7/60 := by
    have hpos := mul_pos hf (sub_pos.mpr hKL)
    have hp := mul_lt_mul_of_pos_right hxfratio hpos
    have htop : (7/15:ℝ)*(f*(L-K))<7/60 := by
      have hh := mul_lt_mul_of_pos_left hfprodKL (by norm_num : (0:ℝ)<7/15)
      nlinarith only [hh]
    have hm : (x/f)*(f*(L-K))=x*(L-K) := ratio_product hf.ne'
    rw [hm] at hp
    nlinarith only [hp,htop]
  have hxGapJL : x*(L-J)<1/5 := by
    have hsum : L-J=(K-J)+(L-K) := by dsimp [L]; ring
    rw [hsum]
    linarith [hxGapJK,hxGapKL]
  have hfLower : (15:ℝ)/7<f := by nlinarith [hxf,hxlower]
  have hLsmall : L-K<(7:ℝ)/60 := by
    have hdiv : L-K<(1/4:ℝ)/f := (lt_div_iff₀ hf).2 (by simpa only [mul_comm] using hfprodKL)
    have hsmall : (1/4:ℝ)/f<7/60 := (div_lt_iff₀ hf).2 (by nlinarith [hfLower])
    exact lt_trans hdiv hsmall
  have hLhi : L<7/8 := by
    have hsum : (2869:ℝ)/4332+7/60<7/8 := by norm_num
    linarith [hKbounds.2,hLsmall,hsum]
  have hLlo : 1/8<L := hKbounds.1.trans hKL
  have hsplit := f_selected_splits_c_at_f_opening hc hf hcmem hfK hcK hmK
  rcases hsplit with hcLclear | hfast
  · have hfLclear : ¬InWay f L := by dsimp [L]; exact not_inWay_at_nextOpening hf
    obtain ⟨NX,hNX⟩ := exists_near_int hwxH
    have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ,nextOpening_eq hNX]; field_simp
    have hxLphase : x*L=(NX:ℝ)+1/8+x*(L-J) := by nlinarith [hxJphase]
    have hxLclear : ¬InWay x L := by
      apply not_inWay_iff.mpr
      apply clear_of_window NX
      · push_cast
        have hp := mul_pos hx (sub_pos.mpr hJL)
        linarith [hxLphase]
      · push_cast
        have hlim : (1:ℝ)/5<3/4 := by norm_num
        linarith [hxLphase,hxGapJL,hlim]
    have h1Lclear : ¬InWay 1 L := by
      apply not_inWay_iff.mpr
      apply clear_of_window (0:ℤ)
      · norm_num; linarith [hLlo]
      · norm_num; linarith [hLhi]
    obtain ⟨q,hq,hwq,hmq⟩ := actual_step_at_no_first_clear hno hLlo hLhi
    have hqc : q≠c := by intro he; subst q; exact hcLclear hwq
    have hqf : q≠f := by intro he; subst q; exact hfLclear hwq
    have hqx : q≠x := by intro he; subst q; exact hxLclear hwq
    have hq1 : q≠1 := by intro he; subst q; exact h1Lclear hwq
    by_cases hqb : q=b
    · subst q
      let N := nextOpening b L
      have hLN : L<N := by dsimp [N]; exact lt_nextOpening hb hwq
      have hmLN : IsMove ds L N := by simpa [N] using hmq
      have hGapbL := opening_gap hb hwq
      have hbprodLN : b*(N-L)<1/4 := by dsimp [N]; exact hGapbL.2
      have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
      have hNgap : N-L<(1:ℝ)/76 := by
        have hh : N-L<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbprodLN)
        exact lt_trans hh hsmallB
      have hNhi : N<7/8 := by
        have hsum : (2869:ℝ)/4332+7/60+1/76<7/8 := by norm_num
        linarith [hKbounds.2,hLsmall,hNgap,hsum]
      have hNlo : 1/8<N := hLlo.trans hLN
      have hbclearN : ¬InWay b N := by dsimp [N]; exact not_inWay_at_nextOpening hb
      have hcratio : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
      have hcprodLN : c*(N-L)<1/12 := by
        have hpos := mul_pos hb (sub_pos.mpr hLN)
        have hp := mul_lt_mul_of_pos_right hcratio hpos
        have htop : (1/3:ℝ)*(b*(N-L))<1/12 := by
          have hh := mul_lt_mul_of_pos_left hbprodLN (by norm_num : (0:ℝ)<1/3)
          nlinarith only [hh]
        have hm : (c/b)*(b*(N-L))=c*(N-L) := ratio_product hb.ne'
        rw [hm] at hp
        nlinarith only [hp,htop]
      have hfbRatio : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfc,hcb])
      have hfprodLN : f*(N-L)<1/28 := by
        have hpos := mul_pos hb (sub_pos.mpr hLN)
        have hp := mul_lt_mul_of_pos_right hfbRatio hpos
        have htop : (1/7:ℝ)*(b*(N-L))<1/28 := by
          have hh := mul_lt_mul_of_pos_left hbprodLN (by norm_num : (0:ℝ)<1/7)
          nlinarith only [hh]
        have hm : (f/b)*(b*(N-L))=f*(N-L) := ratio_product hb.ne'
        rw [hm] at hp
        nlinarith only [hp,htop]
      obtain ⟨NF,hNF⟩ := exists_near_int hfK
      have hfLphase : f*L=(NF:ℝ)+1/8 := by dsimp [L]; exact phase_at_next_opening hf hNF
      have hfNphase : f*N=(NF:ℝ)+1/8+f*(N-L) := by
        calc
          f*N=f*L+f*(N-L) := by ring
          _=(NF:ℝ)+1/8+f*(N-L) := by rw [hfLphase]
      have hfNclear : ¬InWay f N := by
        apply not_inWay_iff.mpr
        apply clear_of_window NF
        · push_cast
          have hp := mul_pos hf (sub_pos.mpr hLN)
          linarith [hfNphase]
        · push_cast
          have hlim : (1:ℝ)/28<3/4 := by norm_num
          linarith [hfNphase,hfprodLN,hlim]
      have hxbRatio' : x/b<1/3 := (div_lt_iff₀ hb).2 (by linarith only [hxb])
      have hxprodLN : x*(N-L)<1/12 := by
        have hpos := mul_pos hb (sub_pos.mpr hLN)
        have hp := mul_lt_mul_of_pos_right hxbRatio' hpos
        have htop : (1/3:ℝ)*(b*(N-L))<1/12 := by
          have hh := mul_lt_mul_of_pos_left hbprodLN (by norm_num : (0:ℝ)<1/3)
          nlinarith only [hh]
        have hm : (x/b)*(b*(N-L))=x*(N-L) := ratio_product hb.ne'
        rw [hm] at hp
        nlinarith only [hp,htop]
      have hxNphase : x*N=(NX:ℝ)+1/8+x*(L-J)+x*(N-L) := by nlinarith [hxJphase]
      have hxNclear : ¬InWay x N := by
        apply not_inWay_iff.mpr
        apply clear_of_window NX
        · push_cast
          have hp := mul_pos hx (sub_pos.mpr (by linarith [hJK,hKL,hLN]))
          linarith [hxNphase]
        · push_cast
          have hlim : (17:ℝ)/60<3/4 := by norm_num
          linarith [hxNphase,hxGapJL,hxprodLN,hlim]
      have h1Nclear : ¬InWay 1 N := by
        apply not_inWay_iff.mpr
        apply clear_of_window (0:ℤ)
        · norm_num; linarith [hNlo]
        · norm_num; linarith [hNhi]
      have hcNprofile : ¬InWay c N ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-c*(N-L)<c*L ∧ c*L≤(n:ℝ)-1/8 ∧
            |c*N-(n:ℝ)|<1/8 := by
        by_cases hcN : InWay c N
        · exact Or.inr (clear_reader_fresh_face hc hLN
            (by linarith [hcprodLN]) hcLclear hcN)
        · exact Or.inl hcN
      obtain ⟨r,hr,hwr,hmN⟩ := actual_step_at_no_first_clear hno hNlo hNhi
      have hr1 : r≠1 := by intro he; subst r; exact h1Nclear hwr
      have hrb : r≠b := by intro he; subst r; exact hbclearN hwr
      have hrf : r≠f := by intro he; subst r; exact hfNclear hwr
      have hrx : r≠x := by intro he; subst r; exact hxNclear hwr
      have hrclear : ¬InWay c N → r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x := by
        intro hcNclear
        have hrc : r≠c := by intro he; subst r; exact hcNclear hwr
        exact ⟨hr1,hrb,hrc,hrf,hrx⟩
      have hractive : InWay c N → r=c ∨
          (r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x) := by
        intro hcN
        by_cases heq : r=c
        · exact Or.inl heq
        · exact Or.inr ⟨hr1,hrb,heq,hrf,hrx⟩
      exact Or.inl ⟨L,rfl,hLlo,hLhi,hcLclear,hfLclear,hxLclear,h1Lclear,
        Or.inr ⟨N,rfl,hwq,hmLN,hNlo,hNhi,hbclearN,hfNclear,
          hxNclear,h1Nclear,hcNprofile,r,hr,hwr,hmN,hrclear,hractive⟩⟩
    · exact Or.inl ⟨L,rfl,hLlo,hLhi,hcLclear,hfLclear,hxLclear,h1Lclear,
        Or.inl ⟨q,hq,hwq,hmq,hqb,hqc,hqf,hqx,hq1⟩⟩
  · exact Or.inr hfast

#print axioms ratio_product
#print axioms phase_at_next_opening
#print axioms opening_gap
#print axioms actual_step_at_no_first_clear
#print axioms f_selected_K_clear_c_at_L_continues
end N8Review.TailKFSelectedClearLDec4V7
