import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-K-F-SELECTED-C-RETURN), V2.
NOT compiled here; root owns the compiler. V1 is preserved unchanged; V1 failed
on heartbeats (line 196, full-context `nlinarith`).

V2 changes only the proof engineering, not the statement or the mathematics:
  * own-opening phases come from the small helper `own_phase`;
  * every travel bound is `ratio_travel` (two monotonicity steps and
    `linarith only`), every time gap is `gap_time`, every clearance after an
    own opening is `clear_after_phase` (explicit endpoints `A < B`);
  * the b-at-L and c-at-L continuations are separate private theorems, and the
    final lonely-or-outsider read is `resolve_at`;
  * every arithmetic step is `linarith only [...]`; no `nlinarith` with the
    full context, no `field_simp` outside `opening_gap`/`own_phase`.

Branch, entry and conclusion are exactly as in V1: both fresh readers c, f are
active at K = nextOpening b J, the actual K maximum selects f,
L = nextOpening f K, and c is ACTIVE at L. The paid returned-second law gives
3f < c and f clear at M = nextOpening c L; the actual L selector is an outsider,
b (then N = nextOpening b L clears all five named readers), or c (then L → M,
and M is lonely, selects an outsider, or selects b, after which
N = nextOpening b M clears all five named readers). Active-only maxima and
ties are retained; exact local travel only; no tail state in this module.
-/

namespace N8Review.ClaudeTailKFReturnDec4CoreV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
open N8Review.TailKFreshReaderRollingDec3V3
open N8Review.TailKFreshReaderRollingDec3V8

/-- A reader's own opening gap is less than a quarter of its period. -/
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

/-- Phase of a reader at its own opening. -/
private theorem own_phase {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    ∃ N : ℤ, s*nextOpening s U=(N:ℝ)+1/8 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  refine ⟨N,?_⟩
  rw [nextOpening_eq hN]
  field_simp

/-- Travel of a slower reader over an interval timed by a faster one. -/
private theorem ratio_travel {a s A B ρ g : ℝ} (hAB : A<B)
    (hratio : a<ρ*s) (hρ : 0<ρ) (hgap : s*(B-A)<g) : a*(B-A)<ρ*g := by
  have hd : 0<B-A := sub_pos.mpr hAB
  have h1 : a*(B-A)<(ρ*s)*(B-A) := mul_lt_mul_of_pos_right hratio hd
  have h2 : ρ*(s*(B-A))<ρ*g := mul_lt_mul_of_pos_left hgap hρ
  linarith only [h1,h2]

/-- A time gap from a reader's own-opening travel bound. -/
private theorem gap_time {s A B g : ℝ} (hs : 0<s) (hprod : s*(B-A)<1/4)
    (hslow : 1/4<g*s) : B-A<g := by
  by_contra h
  have h' : g≤B-A := le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_left h' hs.le
  linarith only [hm,hprod,hslow]

/-- After its own opening at A, a reader stays clear while it travels less
than 3/4 of a lap. -/
private theorem clear_after_phase {s A B : ℝ} {N : ℤ} (hs : 0<s) (hAB : A<B)
    (hA : s*A=(N:ℝ)+1/8) (hgap : s*(B-A)<3/4) : ¬InWay s B := by
  have hpos : 0<s*(B-A) := mul_pos hs (sub_pos.mpr hAB)
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · linarith only [hA,hpos]
  · linarith only [hA,hgap]

/-- The anchor reader 1 is clear strictly inside (1/8, 7/8). -/
private theorem one_clear {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) : ¬InWay 1 P := by
  apply not_inWay_iff.mpr
  apply clear_of_window (0:ℤ)
  · norm_num; linarith only [hlo]
  · norm_num; linarith only [hhi]

/-- Either nobody is in the way (lonely), or the actual move goes to the
opening of an active reader attaining the maximum. No tail state. -/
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

/-- With the five named readers clear at N, N is lonely or selects an
outsider. -/
private theorem resolve_at {ds : Finset ℝ} {b c f x N : ℝ}
    (hbN : ¬InWay b N) (hcN : ¬InWay c N) (hfN : ¬InWay f N)
    (hxN : ¬InWay x N) (h1N : ¬InWay 1 N) :
    Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
      IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x := by
  rcases step_or_lonely ds N with h | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl h
  · have hr1 : r≠1 := by intro he; subst r; exact h1N hwr
    have hrb : r≠b := by intro he; subst r; exact hbN hwr
    have hrc : r≠c := by intro he; subst r; exact hcN hwr
    have hrf : r≠f := by intro he; subst r; exact hfN hwr
    have hrx : r≠x := by intro he; subst r; exact hxN hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hr1,hrb,hrc,hrf,hrx⟩

/-- b selected at L while c is active at L. -/
private theorem branch_b_at_L {ds : Finset ℝ} {b c f x J L M : ℝ} {NF NX : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hcmem : c∈ds)
    (hcb : 3*c<b) (hfb : 7*f<b) (hxb : 3*x<b) (hb19 : 19<b)
    (hJL : J<L) (hLlo : 1/8<L) (hLbound : L<2869/4332+7/60)
    (hML : M≤nextOpening b L)
    (hwbL : InWay b L) (hwcL : InWay c L) (hmbL : IsMove ds L (nextOpening b L))
    (hfLphase : f*L=(NF:ℝ)+1/8) (hxJphase : x*J=(NX:ℝ)+1/8)
    (hxJL : x*(L-J)<1/5) :
    ∃ N : ℝ, N=nextOpening b L ∧ InWay b L ∧ IsMove ds L N ∧ M≤N ∧
      1/8<N ∧ N<7/8 ∧
      ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
      (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
        IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x) := by
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N=nextOpening b L := ⟨_,rfl⟩
  have hLN : L<N := by rw [hN]; exact lt_nextOpening hb hwbL
  have hbprod : b*(N-L)<1/4 := by rw [hN]; exact (opening_gap hb hwbL).2
  have hNgap : N-L<1/76 := gap_time hb hbprod (by linarith only [hb19])
  have hNhi : N<7/8 := by linarith only [hLbound,hNgap]
  have hNlo : 1/8<N := by linarith only [hLlo,hLN]
  have hbN : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
  have hcN : ¬InWay c N := by
    intro hcN
    have hcN' : InWay c (nextOpening b L) := by rw [← hN]; exact hcN
    have hret := returned_second_excludes_first hb hc hcmem hwbL hwcL hmbL hcN'
    linarith only [hret.1,hcb,hc]
  have hfN : ¬InWay f N := by
    have ht := ratio_travel hLN (show f<(1/7)*b by linarith only [hfb])
      (by norm_num) hbprod
    exact clear_after_phase hf hLN hfLphase (by linarith only [ht])
  have hxN : ¬InWay x N := by
    have ht := ratio_travel hLN (show x<(1/3)*b by linarith only [hxb])
      (by norm_num) hbprod
    exact clear_after_phase hx (hJL.trans hLN) hxJphase (by linarith only [ht,hxJL])
  have h1N : ¬InWay 1 N := one_clear hNlo hNhi
  have hmLN : IsMove ds L N := by rw [hN]; exact hmbL
  have hMN : M≤N := by rw [hN]; exact hML
  exact ⟨N,hN,hwbL,hmLN,hMN,hNlo,hNhi,hbN,hcN,hfN,hxN,h1N,
    resolve_at hbN hcN hfN hxN h1N⟩

/-- c selected at L: the move L → M and what M forces. -/
private theorem branch_c_at_L {ds : Finset ℝ} {b c f x J L M : ℝ} {NC NF NX : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x)
    (hcb : 3*c<b) (hfb : 7*f<b) (hxb : 3*x<b) (hb19 : 19<b)
    (hJM : J<M) (hLM : L<M) (hMlo : 1/8<M) (hMbound : M<2869/4332+7/60+7/180)
    (hmLM : IsMove ds L M)
    (hcM : ¬InWay c M) (hfM : ¬InWay f M) (hxM : ¬InWay x M) (h1M : ¬InWay 1 M)
    (hcMphase : c*M=(NC:ℝ)+1/8) (hfLphase : f*L=(NF:ℝ)+1/8)
    (hxJphase : x*J=(NX:ℝ)+1/8)
    (hfLM : f*(M-L)<1/12) (hxJM : x*(M-J)<43/180) :
    IsMove ds L M ∧ 1/8<M ∧ M<7/8 ∧ ¬InWay c M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
      (Fresh.Cascade.LonelyAt ds M ∨
       (∃ q∈ds, InWay q M ∧ IsMove ds M (nextOpening q M) ∧
          q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
       (∃ N : ℝ, N=nextOpening b M ∧ InWay b M ∧ IsMove ds M N ∧
          1/8<N ∧ N<7/8 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
            IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x))) := by
  have hMhi : M<7/8 := by linarith only [hMbound]
  refine ⟨hmLM,hMlo,hMhi,hcM,hxM,h1M,?_⟩
  rcases step_or_lonely ds M with hlon | ⟨q,hq,hwq,hmq⟩
  · exact Or.inl hlon
  have hqc : q≠c := by intro he; subst q; exact hcM hwq
  have hqf : q≠f := by intro he; subst q; exact hfM hwq
  have hqx : q≠x := by intro he; subst q; exact hxM hwq
  have hq1 : q≠1 := by intro he; subst q; exact h1M hwq
  by_cases hqb : q=b
  · subst q
    obtain ⟨N,hN⟩ : ∃ N : ℝ, N=nextOpening b M := ⟨_,rfl⟩
    have hMN : M<N := by rw [hN]; exact lt_nextOpening hb hwq
    have hmMN : IsMove ds M N := by rw [hN]; exact hmq
    have hbprod : b*(N-M)<1/4 := by rw [hN]; exact (opening_gap hb hwq).2
    have hNgap : N-M<1/76 := gap_time hb hbprod (by linarith only [hb19])
    have hNhi : N<7/8 := by linarith only [hMbound,hNgap]
    have hNlo : 1/8<N := by linarith only [hMlo,hMN]
    have hbN : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
    have hcN : ¬InWay c N := by
      have ht := ratio_travel hMN (show c<(1/3)*b by linarith only [hcb])
        (by norm_num) hbprod
      exact clear_after_phase hc hMN hcMphase (by linarith only [ht])
    have hfN : ¬InWay f N := by
      have ht := ratio_travel hMN (show f<(1/7)*b by linarith only [hfb])
        (by norm_num) hbprod
      exact clear_after_phase hf (hLM.trans hMN) hfLphase (by linarith only [ht,hfLM])
    have hxN : ¬InWay x N := by
      have ht := ratio_travel hMN (show x<(1/3)*b by linarith only [hxb])
        (by norm_num) hbprod
      exact clear_after_phase hx (hJM.trans hMN) hxJphase (by linarith only [ht,hxJM])
    have h1N : ¬InWay 1 N := one_clear hNlo hNhi
    exact Or.inr (Or.inr ⟨N,hN,hwq,hmMN,hNlo,hNhi,hbN,hcN,hfN,hxN,h1N,
      resolve_at hbN hcN hfN hxN h1N⟩)
  · exact Or.inr (Or.inl ⟨q,hq,hwq,hmq,hqb,hqc,hqf,hqx,hq1⟩)

/-- Actual f-selected K branch with c active at L = nextOpening f K.
Statement identical to `ClaudeTailKFReturnDec4CoreV1`. -/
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
  have hb1 := hmin b hbmem
  have hc1 := hmin c hcmem
  have hf1 := hmin f hfmem
  have hxlower := hmin x hxmem
  have hb : 0<b := by linarith only [hb1]
  have hc : 0<c := by linarith only [hc1]
  have hf : 0<f := by linarith only [hf1]
  have hx : 0<x := by linarith only [hxlower]
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hbprodJK : b*(K-J)<1/4 := by rw [hK]; exact (opening_gap hb hwBJ).2
  have hxJK : x*(K-J)<1/12 := by
    have ht := ratio_travel hJK (show x<(1/3)*b by linarith only [hxb])
      (by norm_num) hbprodJK
    linarith only [ht]
  -- paid returned-second law at K: f selected, c active at K and at L
  have hret := returned_second_excludes_first hf hc hcmem hfK hcK hmK hwcL
  have hfc3 : 3*f<c := hret.1
  obtain ⟨L,hL⟩ : ∃ L : ℝ, L=nextOpening f K := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M=nextOpening c L := ⟨_,rfl⟩
  have hwcL' : InWay c L := by rw [hL]; exact hwcL
  have hfMclear : ¬InWay f M := by rw [hM,hL]; exact hret.2
  have hKL : K<L := by rw [hL]; exact lt_nextOpening hf hfK
  have hLM : L<M := by rw [hM]; exact lt_nextOpening hc hwcL'
  have hJL : J<L := hJK.trans hKL
  have hJM : J<M := hJL.trans hLM
  have hfprodKL : f*(L-K)<1/4 := by rw [hL]; exact (opening_gap hf hfK).2
  have hcprodLM : c*(M-L)<1/4 := by rw [hM]; exact (opening_gap hc hwcL').2
  -- x travel over K..L and L..M
  have hxKL : x*(L-K)<(7/15)*(1/4) :=
    ratio_travel hKL (show x<(7/15)*f by linarith only [hxf]) (by norm_num) hfprodKL
  have hxJL : x*(L-J)<1/5 := by linarith only [hxJK,hxKL]
  have hxLM : x*(M-L)<(7/45)*(1/4) :=
    ratio_travel hLM (show x<(7/45)*c by linarith only [hxf,hfc3]) (by norm_num) hcprodLM
  have hxJM : x*(M-J)<43/180 := by linarith only [hxJL,hxLM]
  have hfLM' : f*(M-L)<(1/3)*(1/4) :=
    ratio_travel hLM (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcprodLM
  have hfLM : f*(M-L)<1/12 := by linarith only [hfLM']
  -- time bounds
  have hfLower : (15:ℝ)/7<f := by linarith only [hxf,hxlower]
  have hcLower : (45:ℝ)/7<c := by linarith only [hfLower,hfc3]
  have hLsmall : L-K<7/60 := gap_time hf hfprodKL (by linarith only [hfLower])
  have hMsmall : M-L<7/180 := gap_time hc hcprodLM (by linarith only [hcLower])
  have hLbound : L<2869/4332+7/60 := by linarith only [hKbounds.2,hLsmall]
  have hLhi : L<7/8 := by linarith only [hLbound]
  have hLlo : 1/8<L := by linarith only [hKbounds.1,hKL]
  have hMbound : M<2869/4332+7/60+7/180 := by linarith only [hLbound,hMsmall]
  have hMhi : M<7/8 := by linarith only [hMbound]
  have hMlo : 1/8<M := by linarith only [hLlo,hLM]
  -- own-opening phases
  obtain ⟨NX,hNX⟩ := own_phase hx hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ]; exact hNX
  obtain ⟨NC,hNC⟩ := own_phase hc hwcL'
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM]; exact hNC
  obtain ⟨NF,hNF⟩ := own_phase hf hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by rw [hL]; exact hNF
  -- clearances at L and M
  have hfLclear : ¬InWay f L := by rw [hL]; exact not_inWay_at_nextOpening hf
  have hxLclear : ¬InWay x L :=
    clear_after_phase hx hJL hxJphase (by linarith only [hxJL])
  have h1Lclear : ¬InWay 1 L := one_clear hLlo hLhi
  have hcMclear : ¬InWay c M := by rw [hM]; exact not_inWay_at_nextOpening hc
  have hxMclear : ¬InWay x M :=
    clear_after_phase hx hJM hxJphase (by linarith only [hxJM])
  have h1Mclear : ¬InWay 1 M := one_clear hMlo hMhi
  have hfb : 7*f<b := by linarith only [hfc,hcb]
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
  · subst q
    have hmLM : IsMove ds L M := by rw [hM]; exact hmq
    exact Or.inr (Or.inr (branch_c_at_L hb hc hf hx hcb hfb hxb hb19 hJM hLM hMlo
      hMbound hmLM hcMclear hfMclear hxMclear h1Mclear hcMphase hfLphase hxJphase
      hfLM hxJM))
  · by_cases hqb : q=b
    · subst q
      exact Or.inr (Or.inl (branch_b_at_L hb hc hf hx hcmem hcb hfb hxb hb19 hJL
        hLlo hLbound hMq hwq hwcL' hmq hfLphase hxJphase hxJL))
    · exact Or.inl ⟨q,hq,hwq,hmq,hMq,hqb,hqc,hqf,hqx,hq1⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms gap_time
#print axioms clear_after_phase
#print axioms one_clear
#print axioms step_or_lonely
#print axioms resolve_at
#print axioms branch_b_at_L
#print axioms branch_c_at_L
#print axioms f_selected_K_c_active_L_continues

end N8Review.ClaudeTailKFReturnDec4CoreV2
