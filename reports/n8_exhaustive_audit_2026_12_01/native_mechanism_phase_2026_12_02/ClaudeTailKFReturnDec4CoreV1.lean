import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-K-F-SELECTED-C-RETURN). NOT compiled here; root owns the compiler.

Branch owned here: both fresh readers c, f active at K = nextOpening b J, the
actual K maximum selects f, L = nextOpening f K, and c is ACTIVE at L. (The
c-clear-at-L face belongs to the H1 worker.)

What c's actual return forces, from this history only:
  * paid returned-second law at K (f selected, c active at K and at L):
    3f < c, and f is clear at M = nextOpening c L;
  * at L: f clear (own opening), x clear (x·(L-J) < 1/5), anchor 1 clear;
    c active; b unknown;
  * actual L selector q (c is active, so the move exists without any tail
    premise), with the retained weak maximum M ≤ nextOpening q L (ties kept):
      - q outside {b,c,f,x,1}: an outsider at L;
      - q = b: N = nextOpening b L; c clear at N by the paid returned-second
        law (3b < c is impossible), f, x, 1 clear by local travel;
      - q = c: move L → M; c, f, x, 1 clear at M; at M either lonely, or an
        outsider, or b, and then N = nextOpening b M clears all five named
        readers by local travel.
No tail state is assumed: wherever the next instant could have no reader in
the way, the conclusion records `LonelyAt` explicitly. Exact local travel only
(named own-opening gaps); no budget, clock, floor, density or coverage.
-/

namespace N8Review.ClaudeTailKFReturnDec4CoreV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V8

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

/-- At any instant either nobody is in the way (lonely), or the actual
cascade move goes to the opening of an active reader that attains the
maximum. No tail state is used. -/
private theorem step_or_lonely (ds : Finset ℝ) (P : ℝ) :
    Fresh.Cascade.LonelyAt ds P ∨
      ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  by_cases h : ∃ j∈ds, InWay j P
  · obtain ⟨j,hj,hwj⟩ := h
    rcases isMove_step ds P with hfix | ⟨q,hq,hwq,heq,hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact Or.inr ⟨q,hq,hwq,Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩⟩
  · left
    intro d hd
    exact not_inWay_iff.mp (fun hw => h ⟨d,hd,hw⟩)

/-- Actual f-selected K branch with c active at L = nextOpening f K. -/
theorem f_selected_K_c_active_L_continues
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hwcL : InWay c (nextOpening f K)) :
    ∃ L M : ℝ, L=nextOpening f K ∧ M=nextOpening c L ∧ 3*f<c ∧
      1/8<L ∧ L<7/8 ∧ InWay c L ∧ ¬InWay f L ∧ ¬InWay x L ∧ ¬InWay 1 L ∧
      ¬InWay f M ∧
      ((∃ q∈ds, InWay q L ∧ IsMove ds L (nextOpening q L) ∧ M≤nextOpening q L ∧
          q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
       (∃ N : ℝ, N=nextOpening b L ∧ InWay b L ∧ IsMove ds L N ∧ M≤N ∧
          1/8<N ∧ N<7/8 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
            IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x)) ∨
       (IsMove ds L M ∧ 1/8<M ∧ M<7/8 ∧ ¬InWay c M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
          (Fresh.Cascade.LonelyAt ds M ∨
           (∃ q∈ds, InWay q M ∧ IsMove ds M (nextOpening q M) ∧
              q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
           (∃ N : ℝ, N=nextOpening b M ∧ InWay b M ∧ IsMove ds M N ∧
              1/8<N ∧ N<7/8 ∧
              ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
              (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
                IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x))))) := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hxlower : 1≤x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  -- x travel over J..K (b's own opening gap)
  have hGapBJ := opening_gap hb hwBJ
  have hBKprod : b*(K-J)<1/4 := by rw [hK]; exact hGapBJ.2
  have hxbRatio : x/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hxb])
  have hposBJ : 0<b*(K-J) := mul_pos hb (sub_pos.mpr hJK)
  have hp1 := mul_lt_mul_of_pos_right hxbRatio hposBJ
  have hp2 : (1/3:ℝ)*(b*(K-J))<1/12 := by
    have hh := mul_lt_mul_of_pos_left hBKprod (by norm_num : (0:ℝ)<1/3)
    nlinarith
  have hmulx : (x/b)*(b*(K-J))=x*(K-J) := by field_simp [hb.ne'] <;> ring
  have hxGapJK : x*(K-J)<1/12 := by rw [hmulx] at hp1; nlinarith [hp1,hp2]
  -- paid returned-second law at K: f selected, c active at K and at L
  have hret := returned_second_excludes_first hf hc hcmem hfK hcK hmK hwcL
  have hfc3 : 3*f<c := hret.1
  obtain ⟨L,hL⟩ : ∃ L : ℝ, L=nextOpening f K := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M=nextOpening c L := ⟨_,rfl⟩
  have hwcL' : InWay c L := by rw [hL]; exact hwcL
  have hfMclear : ¬InWay f M := by rw [hM,hL]; exact hret.2
  have hKL : K<L := by rw [hL]; exact lt_nextOpening hf hfK
  have hLM : L<M := by rw [hM]; exact lt_nextOpening hc hwcL'
  have hfprodKL : f*(L-K)<1/4 := by rw [hL]; exact (opening_gap hf hfK).2
  have hcprodLM : c*(M-L)<1/4 := by rw [hM]; exact (opening_gap hc hwcL').2
  -- x travel over K..L and L..M
  have hxfratio : x/f<(7:ℝ)/15 := (div_lt_iff₀ hf).2 (by nlinarith [hxf])
  have hxGapKL : x*(L-K)<7/60 := by
    have hpos := mul_pos hf (sub_pos.mpr hKL)
    have hp := mul_lt_mul_of_pos_right hxfratio hpos
    have htop : (7/15:ℝ)*(f*(L-K))<7/60 := by
      have hh := mul_lt_mul_of_pos_left hfprodKL (by norm_num : (0:ℝ)<7/15)
      nlinarith
    have hm : (x/f)*(f*(L-K))=x*(L-K) := by field_simp [hf.ne'] <;> ring
    rw [hm] at hp
    nlinarith
  have hxGapJL : x*(L-J)<1/5 := by
    have hsum : L-J=(K-J)+(L-K) := by ring
    rw [hsum]
    nlinarith [hxGapJK,hxGapKL]
  have hxcratio : x/c<(7:ℝ)/45 := (div_lt_iff₀ hc).2 (by nlinarith [hxf,hfc3])
  have hxGapLM : x*(M-L)<7/180 := by
    have hpos := mul_pos hc (sub_pos.mpr hLM)
    have hp := mul_lt_mul_of_pos_right hxcratio hpos
    have htop : (7/45:ℝ)*(c*(M-L))<7/180 := by
      have hh := mul_lt_mul_of_pos_left hcprodLM (by norm_num : (0:ℝ)<7/45)
      nlinarith
    have hm : (x/c)*(c*(M-L))=x*(M-L) := by field_simp [hc.ne'] <;> ring
    rw [hm] at hp
    nlinarith
  have hxGapJM : x*(M-J)<43/180 := by
    have hsum : M-J=(L-J)+(M-L) := by ring
    rw [hsum]
    nlinarith [hxGapJL,hxGapLM]
  -- time bounds
  have hfLower : (15:ℝ)/7<f := by nlinarith [hxf,hxlower]
  have hcLower : (45:ℝ)/7<c := by linarith [hfLower,hfc3]
  have hLsmall : L-K<(7:ℝ)/60 := by
    have hdiv : L-K<(1/4:ℝ)/f := (lt_div_iff₀ hf).2 (by simpa only [mul_comm] using hfprodKL)
    have hsmall : (1/4:ℝ)/f<7/60 := (div_lt_iff₀ hf).2 (by nlinarith [hfLower])
    exact lt_trans hdiv hsmall
  have hMsmall : M-L<(7:ℝ)/180 := by
    have hdiv : M-L<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hcprodLM)
    have hsmall : (1/4:ℝ)/c<7/180 := (div_lt_iff₀ hc).2 (by nlinarith [hcLower])
    exact lt_trans hdiv hsmall
  have hLhi : L<7/8 := by
    have hsum : (2869:ℝ)/4332+7/60<7/8 := by norm_num
    linarith [hKbounds.2,hLsmall,hsum]
  have hLlo : 1/8<L := hKbounds.1.trans hKL
  have hMhi : M<7/8 := by
    have hsum : (2869:ℝ)/4332+7/60+7/180<7/8 := by norm_num
    linarith [hKbounds.2,hLsmall,hMsmall,hsum]
  have hMlo : 1/8<M := hLlo.trans hLM
  -- clearances at L
  have hfLclear : ¬InWay f L := by rw [hL]; exact not_inWay_at_nextOpening hf
  obtain ⟨NX,hNX⟩ := exists_near_int hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ,nextOpening_eq hNX]; field_simp
  have hxLphase : x*L=(NX:ℝ)+1/8+x*(L-J) := by nlinarith [hxJphase]
  have hxLclear : ¬InWay x L := by
    apply not_inWay_iff.mpr
    apply clear_of_window NX
    · have hp := mul_pos hx (sub_pos.mpr (hJK.trans hKL))
      linarith [hxLphase]
    · have hlim : (1:ℝ)/5<3/4 := by norm_num
      linarith [hxLphase,hxGapJL,hlim]
  have h1Lclear : ¬InWay 1 L := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num; linarith [hLlo]
    · norm_num; linarith [hLhi]
  -- clearances at M
  have hcMclear : ¬InWay c M := by rw [hM]; exact not_inWay_at_nextOpening hc
  have hJM : J<M := hJK.trans (hKL.trans hLM)
  have hxMphase : x*M=(NX:ℝ)+1/8+x*(M-J) := by nlinarith [hxJphase]
  have hxMclear : ¬InWay x M := by
    apply not_inWay_iff.mpr
    apply clear_of_window NX
    · have hp := mul_pos hx (sub_pos.mpr hJM)
      linarith [hxMphase]
    · have hlim : (43:ℝ)/180<3/4 := by norm_num
      linarith [hxMphase,hxGapJM,hlim]
  have h1Mclear : ¬InWay 1 M := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num; linarith [hMlo]
    · norm_num; linarith [hMhi]
  -- phases of c (opening M) and f (opening L)
  obtain ⟨NC,hNC⟩ := exists_near_int hwcL'
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM,nextOpening_eq hNC]; field_simp
  obtain ⟨NF,hNF⟩ := exists_near_int hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by rw [hL,nextOpening_eq hNF]; field_simp
  have hcbRatio : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
  have hfbRatio : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfc,hcb])
  have hfcRatio : f/c<1/3 := (div_lt_iff₀ hc).2 (by nlinarith [hfc3])
  have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
  have hfprodLM : f*(M-L)<1/12 := by
    have hpos := mul_pos hc (sub_pos.mpr hLM)
    have hp := mul_lt_mul_of_pos_right hfcRatio hpos
    have htop : (1/3:ℝ)*(c*(M-L))<1/12 := by
      have hh := mul_lt_mul_of_pos_left hcprodLM (by norm_num : (0:ℝ)<1/3)
      nlinarith
    have hm : (f/c)*(c*(M-L))=f*(M-L) := by field_simp [hc.ne'] <;> ring
    rw [hm] at hp
    nlinarith
  -- actual L selector: c is active, so the move exists without a tail state
  rcases isMove_step ds L with hfix | ⟨q,hq,hwq,heq,hmax⟩
  · exact (hfix.1 c hcmem hwcL').elim
  have hmq : IsMove ds L (nextOpening q L) :=
    Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩
  have hMq : M≤nextOpening q L := by
    rw [hM]
    exact (actual_K_max_compares_active_readers hmq hq hwq hcmem hwcL' hcmem hwcL').1
  refine ⟨L,M,hL,hM,hfc3,hLlo,hLhi,hwcL',hfLclear,hxLclear,h1Lclear,hfMclear,?_⟩
  have hqf : q≠f := by intro he; subst q; exact hfLclear hwq
  have hqx : q≠x := by intro he; subst q; exact hxLclear hwq
  have hq1 : q≠1 := by intro he; subst q; exact h1Lclear hwq
  by_cases hqc : q=c
  · -- c selected at L: move L → M
    subst q
    have hmLM : IsMove ds L M := by rw [hM]; exact hmq
    right; right
    refine ⟨hmLM,hMlo,hMhi,hcMclear,hxMclear,h1Mclear,?_⟩
    rcases step_or_lonely ds M with hlon | ⟨q',hq',hwq',hmq'⟩
    · exact Or.inl hlon
    · have hq'c : q'≠c := by intro he; subst q'; exact hcMclear hwq'
      have hq'f : q'≠f := by intro he; subst q'; exact hfMclear hwq'
      have hq'x : q'≠x := by intro he; subst q'; exact hxMclear hwq'
      have hq'1 : q'≠1 := by intro he; subst q'; exact h1Mclear hwq'
      by_cases hq'b : q'=b
      · subst q'
        obtain ⟨N,hN⟩ : ∃ N : ℝ, N=nextOpening b M := ⟨_,rfl⟩
        have hMN : M<N := by rw [hN]; exact lt_nextOpening hb hwq'
        have hmMN : IsMove ds M N := by rw [hN]; exact hmq'
        have hbprodMN : b*(N-M)<1/4 := by rw [hN]; exact (opening_gap hb hwq').2
        have hNgap : N-M<(1:ℝ)/76 := by
          have hh : N-M<(1/4:ℝ)/b :=
            (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbprodMN)
          exact lt_trans hh hsmallB
        have hNhi : N<7/8 := by
          have hsum : (2869:ℝ)/4332+7/60+7/180+1/76<7/8 := by norm_num
          linarith [hKbounds.2,hLsmall,hMsmall,hNgap,hsum]
        have hNlo : 1/8<N := hMlo.trans hMN
        have hbNclear : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
        have hcprodMN : c*(N-M)<1/12 := by
          have hpos := mul_pos hb (sub_pos.mpr hMN)
          have hp := mul_lt_mul_of_pos_right hcbRatio hpos
          have htop : (1/3:ℝ)*(b*(N-M))<1/12 := by
            have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/3)
            nlinarith
          have hm : (c/b)*(b*(N-M))=c*(N-M) := by field_simp [hb.ne'] <;> ring
          rw [hm] at hp
          nlinarith
        have hcNphase : c*N=(NC:ℝ)+1/8+c*(N-M) := by nlinarith [hcMphase]
        have hcNclear : ¬InWay c N := by
          apply not_inWay_iff.mpr
          apply clear_of_window NC
          · have hp := mul_pos hc (sub_pos.mpr hMN)
            linarith [hcNphase]
          · have hlim : (1:ℝ)/12<3/4 := by norm_num
            linarith [hcNphase,hcprodMN,hlim]
        have hfprodMN : f*(N-M)<1/28 := by
          have hpos := mul_pos hb (sub_pos.mpr hMN)
          have hp := mul_lt_mul_of_pos_right hfbRatio hpos
          have htop : (1/7:ℝ)*(b*(N-M))<1/28 := by
            have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/7)
            nlinarith
          have hm : (f/b)*(b*(N-M))=f*(N-M) := by field_simp [hb.ne'] <;> ring
          rw [hm] at hp
          nlinarith
        have hfNphase : f*N=(NF:ℝ)+1/8+f*(M-L)+f*(N-M) := by nlinarith [hfLphase]
        have hfNclear : ¬InWay f N := by
          apply not_inWay_iff.mpr
          apply clear_of_window NF
          · have hp1 := mul_pos hf (sub_pos.mpr hLM)
            have hp2 := mul_pos hf (sub_pos.mpr hMN)
            linarith [hfNphase]
          · have hlim : (1:ℝ)/12+1/28<3/4 := by norm_num
            linarith [hfNphase,hfprodLM,hfprodMN,hlim]
        have hxprodMN : x*(N-M)<1/12 := by
          have hpos := mul_pos hb (sub_pos.mpr hMN)
          have hp := mul_lt_mul_of_pos_right hxbRatio hpos
          have htop : (1/3:ℝ)*(b*(N-M))<1/12 := by
            have hh := mul_lt_mul_of_pos_left hbprodMN (by norm_num : (0:ℝ)<1/3)
            nlinarith
          have hm : (x/b)*(b*(N-M))=x*(N-M) := by field_simp [hb.ne'] <;> ring
          rw [hm] at hp
          nlinarith
        have hxNphase : x*N=(NX:ℝ)+1/8+x*(M-J)+x*(N-M) := by nlinarith [hxJphase]
        have hxNclear : ¬InWay x N := by
          apply not_inWay_iff.mpr
          apply clear_of_window NX
          · have hp1 := mul_pos hx (sub_pos.mpr hJM)
            have hp2 := mul_pos hx (sub_pos.mpr hMN)
            linarith [hxNphase]
          · have hlim : (43:ℝ)/180+1/12<3/4 := by norm_num
            linarith [hxNphase,hxGapJM,hxprodMN,hlim]
        have h1Nclear : ¬InWay 1 N := by
          apply not_inWay_iff.mpr
          apply clear_of_window (0:ℤ)
          · norm_num; linarith [hNlo]
          · norm_num; linarith [hNhi]
        rcases step_or_lonely ds N with hlonN | ⟨r,hr,hwr,hmr⟩
        · exact Or.inr (Or.inr ⟨N,hN,hwq',hmMN,hNlo,hNhi,hbNclear,hcNclear,
            hfNclear,hxNclear,h1Nclear,Or.inl hlonN⟩)
        · have hr1 : r≠1 := by intro he; subst r; exact h1Nclear hwr
          have hrb : r≠b := by intro he; subst r; exact hbNclear hwr
          have hrc : r≠c := by intro he; subst r; exact hcNclear hwr
          have hrf : r≠f := by intro he; subst r; exact hfNclear hwr
          have hrx : r≠x := by intro he; subst r; exact hxNclear hwr
          exact Or.inr (Or.inr ⟨N,hN,hwq',hmMN,hNlo,hNhi,hbNclear,hcNclear,
            hfNclear,hxNclear,h1Nclear,Or.inr ⟨r,hr,hwr,hmr,hr1,hrb,hrc,hrf,hrx⟩⟩)
      · exact Or.inr (Or.inl ⟨q',hq',hwq',hmq',hq'b,hq'c,hq'f,hq'x,hq'1⟩)
  · by_cases hqb : q=b
    · -- b selected at L (its opening is at least c's opening M)
      subst q
      obtain ⟨N,hN⟩ : ∃ N : ℝ, N=nextOpening b L := ⟨_,rfl⟩
      have hLN : L<N := by rw [hN]; exact lt_nextOpening hb hwq
      have hmLN : IsMove ds L N := by rw [hN]; exact hmq
      have hMN : M≤N := by rw [hN]; exact hMq
      have hbprodLN : b*(N-L)<1/4 := by rw [hN]; exact (opening_gap hb hwq).2
      have hNgap : N-L<(1:ℝ)/76 := by
        have hh : N-L<(1/4:ℝ)/b :=
          (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbprodLN)
        exact lt_trans hh hsmallB
      have hNhi : N<7/8 := by
        have hsum : (2869:ℝ)/4332+7/60+1/76<7/8 := by norm_num
        linarith [hKbounds.2,hLsmall,hNgap,hsum]
      have hNlo : 1/8<N := hLlo.trans hLN
      have hbNclear : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
      have hcNclear : ¬InWay c N := by
        intro hcN
        have hcN' : InWay c (nextOpening b L) := by rw [← hN]; exact hcN
        have hreturn := returned_second_excludes_first hb hc hcmem hwq hwcL' hmq hcN'
        linarith [hreturn.1,hcb,hc]
      have hfprodLN : f*(N-L)<1/28 := by
        have hpos := mul_pos hb (sub_pos.mpr hLN)
        have hp := mul_lt_mul_of_pos_right hfbRatio hpos
        have htop : (1/7:ℝ)*(b*(N-L))<1/28 := by
          have hh := mul_lt_mul_of_pos_left hbprodLN (by norm_num : (0:ℝ)<1/7)
          nlinarith
        have hm : (f/b)*(b*(N-L))=f*(N-L) := by field_simp [hb.ne'] <;> ring
        rw [hm] at hp
        nlinarith
      have hfNphase : f*N=(NF:ℝ)+1/8+f*(N-L) := by nlinarith [hfLphase]
      have hfNclear : ¬InWay f N := by
        apply not_inWay_iff.mpr
        apply clear_of_window NF
        · have hp := mul_pos hf (sub_pos.mpr hLN)
          linarith [hfNphase]
        · have hlim : (1:ℝ)/28<3/4 := by norm_num
          linarith [hfNphase,hfprodLN,hlim]
      have hxprodLN : x*(N-L)<1/12 := by
        have hpos := mul_pos hb (sub_pos.mpr hLN)
        have hp := mul_lt_mul_of_pos_right hxbRatio hpos
        have htop : (1/3:ℝ)*(b*(N-L))<1/12 := by
          have hh := mul_lt_mul_of_pos_left hbprodLN (by norm_num : (0:ℝ)<1/3)
          nlinarith
        have hm : (x/b)*(b*(N-L))=x*(N-L) := by field_simp [hb.ne'] <;> ring
        rw [hm] at hp
        nlinarith
      have hxNphase : x*N=(NX:ℝ)+1/8+x*(L-J)+x*(N-L) := by nlinarith [hxJphase]
      have hxNclear : ¬InWay x N := by
        apply not_inWay_iff.mpr
        apply clear_of_window NX
        · have hp1 := mul_pos hx (sub_pos.mpr (hJK.trans hKL))
          have hp2 := mul_pos hx (sub_pos.mpr hLN)
          linarith [hxNphase]
        · have hlim : (1:ℝ)/5+1/12<3/4 := by norm_num
          linarith [hxNphase,hxGapJL,hxprodLN,hlim]
      have h1Nclear : ¬InWay 1 N := by
        apply not_inWay_iff.mpr
        apply clear_of_window (0:ℤ)
        · norm_num; linarith [hNlo]
        · norm_num; linarith [hNhi]
      right; left
      rcases step_or_lonely ds N with hlonN | ⟨r,hr,hwr,hmr⟩
      · exact ⟨N,hN,hwq,hmLN,hMN,hNlo,hNhi,hbNclear,hcNclear,hfNclear,
          hxNclear,h1Nclear,Or.inl hlonN⟩
      · have hr1 : r≠1 := by intro he; subst r; exact h1Nclear hwr
        have hrb : r≠b := by intro he; subst r; exact hbNclear hwr
        have hrc : r≠c := by intro he; subst r; exact hcNclear hwr
        have hrf : r≠f := by intro he; subst r; exact hfNclear hwr
        have hrx : r≠x := by intro he; subst r; exact hxNclear hwr
        exact ⟨N,hN,hwq,hmLN,hMN,hNlo,hNhi,hbNclear,hcNclear,hfNclear,
          hxNclear,h1Nclear,Or.inr ⟨r,hr,hwr,hmr,hr1,hrb,hrc,hrf,hrx⟩⟩
    · -- an outsider is selected at L, with M ≤ its opening retained
      left
      exact ⟨q,hq,hwq,hmq,hMq,hqb,hqc,hqf,hqx,hq1⟩

#print axioms opening_gap
#print axioms step_or_lonely
#print axioms f_selected_K_c_active_L_continues

end N8Review.ClaudeTailKFReturnDec4CoreV1
