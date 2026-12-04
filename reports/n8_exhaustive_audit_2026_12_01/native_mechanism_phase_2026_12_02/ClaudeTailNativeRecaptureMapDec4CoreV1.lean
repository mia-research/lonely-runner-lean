import ClaudeTailFreshYRecaptureDec4CoreV2

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-NATIVE-RECAPTURE-MAP). NOT compiled here; root is the sole serial
compiler. Reuses the checked public `fresh_entry_strip` and
`selected_step_dichotomy` of `ClaudeTailFreshYRecaptureDec4CoreV2`.

* `slow_entry_after_fast_step`: ONE statement for the native step "slow reader
  s, clear at T, in way at q's own opening U = nextOpening q T with 3s ≤ q,
  actually selected at U, V = nextOpening s U". Its instances are
  (q,s,T,U,V) = (b,y,M,N,P) (LOW face), (c,f,P,R,S) (fresh f), and
  (c,x,S,T,V) (fresh x below). q's selection at T is NOT a premise.
* `retained_through_step`: a reader with own phase at A and cumulative travel
  at most g up to V stays clear at the opening of the fast reader selected at
  V whenever g + ρ/4 ≤ 3/4 (s ≤ ρq). Named local travel only.
* `fresh_x_entry_at_T`, `fresh_x_selected_at_T`: x clear at S and in way at
  T = nextOpening c S; label advance n_x + 1 ≤ k, 3/4 < x(T-J), 14y < 15x
  derived from x's own phase at J and the travel J -> T; if x is actually
  selected at T, the step T -> V is the third instance of the map.
* `actual_word_fresh_x`: the same from the actual word's opening identities.
-/

namespace N8Review.ClaudeTailNativeRecaptureMapDec4CoreV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
open N8Review.TailKFreshReaderRollingDec3V8
open N8Review.ClaudeTailFreshYRecaptureDec4CoreV2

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

private theorem own_phase {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    ∃ N : ℤ, s*nextOpening s U=(N:ℝ)+1/8 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  refine ⟨N,?_⟩
  rw [nextOpening_eq hN]
  field_simp

private theorem ratio_travel {a s A B ρ g : ℝ} (hAB : A<B)
    (hratio : a<ρ*s) (hρ : 0<ρ) (hgap : s*(B-A)<g) : a*(B-A)<ρ*g := by
  have hd : 0<B-A := sub_pos.mpr hAB
  have h1 : a*(B-A)<(ρ*s)*(B-A) := mul_lt_mul_of_pos_right hratio hd
  have h2 : ρ*(s*(B-A))<ρ*g := mul_lt_mul_of_pos_left hgap hρ
  linarith only [h1,h2]

private theorem ratio_travel_le {a s A B ρ g : ℝ} (hAB : A<B)
    (hratio : a≤ρ*s) (hρ : 0<ρ) (hgap : s*(B-A)<g) : a*(B-A)<ρ*g := by
  have hd : 0<B-A := sub_pos.mpr hAB
  have h1 : a*(B-A)≤(ρ*s)*(B-A) := mul_le_mul_of_nonneg_right hratio hd.le
  have h2 : ρ*(s*(B-A))<ρ*g := mul_lt_mul_of_pos_left hgap hρ
  linarith only [h1,h2]

private theorem gap_time {s A B g : ℝ} (hs : 0<s) (hprod : s*(B-A)<1/4)
    (hslow : 1/4<g*s) : B-A<g := by
  by_contra h
  have h' : g≤B-A := le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_left h' hs.le
  linarith only [hm,hprod,hslow]

private theorem clear_after_phase {s A B : ℝ} {N : ℤ} (hs : 0<s) (hAB : A<B)
    (hA : s*A=(N:ℝ)+1/8) (hgap : s*(B-A)<3/4) : ¬InWay s B := by
  have hpos : 0<s*(B-A) := mul_pos hs (sub_pos.mpr hAB)
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · linarith only [hA,hpos]
  · linarith only [hA,hgap]

/-- Recapture after an own opening needs more than 3/4 of travel (local copy
of the private helper of the same name in the imported module). -/
private theorem recapture_window {s U V : ℝ} {k : ℤ} (hs : 0<s) (hUV : U<V)
    (hU : s*U=(k:ℝ)+1/8) (hw : InWay s V) : 3/4<s*(V-U) := by
  by_contra h
  have h' : s*(V-U)≤3/4 := le_of_not_gt h
  have hpos : 0<s*(V-U) := mul_pos hs (sub_pos.mpr hUV)
  exact (not_inWay_iff.mpr (clear_of_window k (by linarith only [hU,hpos])
    (by linarith only [hU,h']))) hw

private theorem int_step {a b : ℤ} (h : (a:ℝ) < (b:ℝ)) : (a:ℝ)+1 ≤ (b:ℝ) := by
  have h2 : a < b := by exact_mod_cast h
  have h3 : a + 1 ≤ b := by omega
  exact_mod_cast h3

/-- The native slow-entry step (the recapture map). -/
theorem slow_entry_after_fast_step {ds : Finset ℝ}
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {q s T U V : ℝ} (hq : 0<q) (hs : 0<s) (hqs : 3*s≤q)
    (hwqT : InWay q T) (hU : U=nextOpening q T)
    (hsT : ¬InWay s T) (hsU : InWay s U)
    (hV : V=nextOpening s U) (hmU : IsMove ds U V) :
    ∃ mq k : ℤ, q*U=(mq:ℝ)+1/8 ∧ s*V=(k:ℝ)+1/8 ∧ T<U ∧ U<V ∧
      s*(U-T)<1/12 ∧ (k:ℝ)-1/8-1/12<s*T ∧ s*T≤(k:ℝ)-1/8 ∧
      (k:ℝ)-1/8<s*U ∧ s*U<(k:ℝ)-1/24 ∧ 1/6<s*(V-U) ∧ s*(V-U)<1/4 ∧
      1/2<q*(V-U) ∧ (InWay q V → 3/4<q*(V-U)) ∧ ¬InWay q U ∧ ¬InWay s V ∧
      (Fresh.Cascade.LonelyAt ds V ∨ ∃ r∈ds, InWay r V ∧
        IsMove ds V (nextOpening r V) ∧ r≠s ∧ (InWay r U → 3*s≤r)) := by
  have hTU : T<U := by rw [hU]; exact lt_nextOpening hq hwqT
  have hqprod : q*(U-T)<1/4 := by rw [hU]; exact (opening_gap hq hwqT).2
  obtain ⟨mq,hmq⟩ := own_phase hq hwqT
  have hqU : q*U=(mq:ℝ)+1/8 := by rw [hU]; exact hmq
  have hsUT : s*(U-T)<(1/3)*(1/4) :=
    ratio_travel_le hTU (show s≤(1/3)*q by linarith only [hqs]) (by norm_num) hqprod
  obtain ⟨k,hk0,hklo,hkhi⟩ := fresh_entry_strip hs hTU hsT hsU
    (show s*(U-T)<1/12 by linarith only [hsUT])
  have hsV : s*V=(k:ℝ)+1/8 := by rw [hV]; exact hk0
  have hUV : U<V := by rw [hV]; exact lt_nextOpening hs hsU
  have hsprod : s*(V-U)<1/4 := by rw [hV]; exact (opening_gap hs hsU).2
  have hsUlo : (k:ℝ)-1/8<s*U := by linarith only [hsV,hsprod]
  have hsUhi : s*U<(k:ℝ)-1/24 := by linarith only [hkhi,hsUT]
  have hsVU : 1/6<s*(V-U) := by linarith only [hsV,hsUhi]
  have h3 : (3*s)*(V-U)≤q*(V-U) := mul_le_mul_of_nonneg_right hqs (sub_pos.mpr hUV).le
  have hqVU : 1/2<q*(V-U) := by linarith only [h3,hsVU]
  have hqrec : InWay q V → 3/4<q*(V-U) := fun hw => recapture_window hq hUV hqU hw
  have hqUc : ¬InWay q U := by rw [hU]; exact not_inWay_at_nextOpening hq
  have hsVc : ¬InWay s V := by rw [hV]; exact not_inWay_at_nextOpening hs
  have hdich := selected_step_dichotomy hmin hs hsU (by rw [← hV]; exact hmU)
  rw [← hV] at hdich
  exact ⟨mq,k,hqU,hsV,hTU,hUV,by linarith only [hsUT],hklo,hkhi,hsUlo,hsUhi,
    hsVU,hsprod,hqVU,hqrec,hqUc,hsVc,hdich⟩

/-- Retention through a fast reader's step, from the slow reader's own phase
and its cumulative travel. -/
theorem retained_through_step {s q A V W g ρ : ℝ} {k : ℤ} (hs : 0<s) (hq : 0<q)
    (hρ : 0<ρ) (hsq : s≤ρ*q) (hAV : A<V) (hA : s*A=(k:ℝ)+1/8)
    (hcum : s*(V-A)≤g) (hwq : InWay q V) (hW : W=nextOpening q V)
    (hsum : g+ρ*(1/4)≤3/4) : ¬InWay s W := by
  have hVW : V<W := by rw [hW]; exact lt_nextOpening hq hwq
  have hqprod : q*(W-V)<1/4 := by rw [hW]; exact (opening_gap hq hwq).2
  have ht := ratio_travel_le hVW hsq hρ hqprod
  exact clear_after_phase hs (hAV.trans hVW) hA (by linarith only [ht,hcum,hsum])

/-- x clear at S and in way at T = nextOpening c S: entry data derived from
x's own phase at J and the actual travel J -> T. -/
theorem fresh_x_entry_at_T {c f x y J N P R S T : ℝ} {nx ny : ℤ}
    (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y)
    (hfc3 : 3*f<c) (hxf : 15*x<7*f)
    (hJN : J<N) (hNP : N<P) (hPR : P<R) (hRS : R<S)
    (hxJ : x*J=(nx:ℝ)+1/8) (hxNJ : x*(N-J)<43/180+1/12)
    (hyPN : y*(P-N)<1/4) (hyP : y*P=(ny:ℝ)+1/8)
    (hcRP : c*(R-P)<1/4) (hfSR : f*(S-R)<1/4)
    (hwcS : InWay c S) (hT : T=nextOpening c S)
    (hxS : ¬InWay x S) (hxT : InWay x T) :
    ∃ k : ℤ, S<T ∧ (nx:ℝ)+1≤(k:ℝ) ∧ 3/4<x*(T-J) ∧ 14*y<15*x ∧
      (k:ℝ)-1/8-7/180<x*S ∧ x*S≤(k:ℝ)-1/8 ∧
      (k:ℝ)-1/8<x*T ∧ x*T<(k:ℝ)-31/360 ∧ x*nextOpening x T=(k:ℝ)+1/8 ∧
      y*(T-P)<1/24+1/8+1/24 ∧ ¬InWay y T := by
  have hST : S<T := by rw [hT]; exact lt_nextOpening hc hwcS
  have hcTS : c*(T-S)<1/4 := by rw [hT]; exact (opening_gap hc hwcS).2
  have hx7c : x<(7/45)*c := by linarith only [hxf,hfc3]
  have hxRP : x*(R-P)<(7/45)*(1/4) := ratio_travel hPR hx7c (by norm_num) hcRP
  have hxSR : x*(S-R)<(7/15)*(1/4) :=
    ratio_travel hRS (show x<(7/15)*f by linarith only [hxf]) (by norm_num) hfSR
  have hxTS : x*(T-S)<(7/45)*(1/4) := ratio_travel hST hx7c (by norm_num) hcTS
  obtain ⟨k,hk0,hklo,hkhi⟩ := fresh_entry_strip hx hST hxS hxT
    (show x*(T-S)<7/180 by linarith only [hxTS])
  have hJS : J<S := hJN.trans (hNP.trans (hPR.trans hRS))
  have hxSJ : 0<x*(S-J) := mul_pos hx (sub_pos.mpr hJS)
  have hadv : (nx:ℝ)+1≤(k:ℝ) := int_step (by linarith only [hxJ,hxSJ,hkhi])
  have hxTprod : x*(nextOpening x T-T)<1/4 := (opening_gap hx hxT).2
  have hxTlo : (k:ℝ)-1/8<x*T := by linarith only [hk0,hxTprod]
  have hxThi : x*T<(k:ℝ)-31/360 := by linarith only [hkhi,hxTS]
  have hrec : 3/4<x*(T-J) := by linarith only [hxTlo,hadv,hxJ]
  have h1415 : 14*y<15*x := by
    by_contra hcon
    have hle : x≤(14/15)*y := by linarith only [le_of_not_gt hcon]
    have ht := ratio_travel_le hNP hle (by norm_num) hyPN
    linarith only [ht,hrec,hxNJ,hxRP,hxSR,hxTS]
  have hyc : y<(1/6)*c := by linarith only [h1415,hx7c]
  have hyf : y<(1/2)*f := by linarith only [h1415,hxf]
  have hyRP : y*(R-P)<(1/6)*(1/4) := ratio_travel hPR hyc (by norm_num) hcRP
  have hySR : y*(S-R)<(1/2)*(1/4) := ratio_travel hRS hyf (by norm_num) hfSR
  have hyTS : y*(T-S)<(1/6)*(1/4) := ratio_travel hST hyc (by norm_num) hcTS
  have hyTP : y*(T-P)<1/24+1/8+1/24 := by linarith only [hyRP,hySR,hyTS]
  have hyTc : ¬InWay y T :=
    clear_after_phase hy (hPR.trans (hRS.trans hST)) hyP (by linarith only [hyTP])
  exact ⟨k,hST,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hk0,hyTP,hyTc⟩

/-- x actually selected at T: the step T -> V = nextOpening x T is the map's
third instance (q,s,T,U,V) = (c,x,S,T,V); y is retained through it. -/
theorem fresh_x_selected_at_T {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {c f x y J N P R S T V : ℝ} {nx ny : ℤ}
    (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y)
    (hfc3 : 3*f<c) (hxf : 15*x<7*f)
    (hJN : J<N) (hNP : N<P) (hPR : P<R) (hRS : R<S)
    (hxJ : x*J=(nx:ℝ)+1/8) (hxNJ : x*(N-J)<43/180+1/12)
    (hyPN : y*(P-N)<1/4) (hyP : y*P=(ny:ℝ)+1/8)
    (hcRP : c*(R-P)<1/4) (hfSR : f*(S-R)<1/4)
    (hwcS : InWay c S) (hT : T=nextOpening c S)
    (hxS : ¬InWay x S) (hxT : InWay x T)
    (hV : V=nextOpening x T) (hmT : IsMove ds T V) :
    ∃ k mc : ℤ, S<T ∧ T<V ∧ (nx:ℝ)+1≤(k:ℝ) ∧ 3/4<x*(T-J) ∧ 14*y<15*x ∧
      (k:ℝ)-1/8-7/180<x*S ∧ x*S≤(k:ℝ)-1/8 ∧
      (k:ℝ)-1/8<x*T ∧ x*T<(k:ℝ)-31/360 ∧
      x*V=(k:ℝ)+1/8 ∧ 19/90<x*(V-T) ∧ x*(V-T)<1/4 ∧
      c*T=(mc:ℝ)+1/8 ∧ 1/2<c*(V-T) ∧ (InWay c V → 3/4<c*(V-T)) ∧
      y*(V-P)<10/21 ∧ ¬InWay y T ∧ ¬InWay y V ∧ ¬InWay x V ∧
      (Fresh.Cascade.LonelyAt ds V ∨ ∃ r∈ds, InWay r V ∧
        IsMove ds V (nextOpening r V) ∧ r≠x ∧ r≠y ∧ (InWay r T → 3*x≤r)) := by
  obtain ⟨k,hST,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hk0,hyTP,hyTc⟩ :=
    fresh_x_entry_at_T hc hf hx hy hfc3 hxf hJN hNP hPR hRS hxJ hxNJ hyPN hyP
      hcRP hfSR hwcS hT hxS hxT
  have hxc3 : 3*x≤c := by linarith only [hxf,hfc3,hc]
  obtain ⟨mc,_k',hcT,_hxV',_hST',hTV,_hxTS,_hl1,_hl2,_hl3,_hl4,_hl5,hxVT,hcVT,hcrec,
      _hcTc,hxVc,hdich⟩ :=
    slow_entry_after_fast_step hmin hc hx hxc3 hwcS hT hxS hxT hV hmT
  have hxV : x*V=(k:ℝ)+1/8 := by rw [hV]; exact hk0
  have hxVlo : 19/90<x*(V-T) := by linarith only [hxV,hxThi]
  have hyx : y≤(15/14)*x := by linarith only [h1415]
  have hyVT : y*(V-T)<(15/14)*(1/4) := by
    have hxprod : x*(V-T)<1/4 := hxVT
    exact ratio_travel_le hTV hyx (by norm_num) hxprod
  have hyVP : y*(V-P)<10/21 := by linarith only [hyTP,hyVT]
  have hPT : P<T := hPR.trans (hRS.trans hST)
  have hyVc : ¬InWay y V :=
    retained_through_step hy hx (by norm_num) hyx hPT hyP hyTP.le hxT hV (by norm_num)
  have hres : Fresh.Cascade.LonelyAt ds V ∨ ∃ r∈ds, InWay r V ∧
      IsMove ds V (nextOpening r V) ∧ r≠x ∧ r≠y ∧ (InWay r T → 3*x≤r) := by
    rcases hdich with hl | ⟨r,hr,hwr,hmr,hrx,hrT⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrx,?_,hrT⟩
      intro he
      subst r
      exact hyVc hwr
  exact ⟨k,mc,hST,hTV,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hxV,hxVlo,hxVT,
    hcT,hcVT,hcrec,hyVP,hyTc,hyVc,hxVc,hres⟩

/-- Local bounds of the actual word up to N = nextOpening b M (private copy;
`hf` included for f < b/7 as in the root fix). -/
private theorem chain_bounds {ds : Finset ℝ} {b c f x H J K L M N : ℝ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hxlower : 1≤x)
    (hcmem : c∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M) :
    3*f<c ∧ J<L ∧ L<M ∧ M<N ∧ 1/8<N ∧
      N<2869/4332+7/60+7/180+1/76 ∧
      c*(N-M)<1/12 ∧ f*(N-L)<1/12+1/28 ∧ x*(N-J)<43/180+1/12 := by
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi
    hwxH hJ hwBJ hK
  have hJK : J<K := by rw [hK]; exact lt_nextOpening hb hwBJ
  have hbprodJK : b*(K-J)<1/4 := by rw [hK]; exact (opening_gap hb hwBJ).2
  have hxJK : x*(K-J)<(1/3)*(1/4) :=
    ratio_travel hJK (show x<(1/3)*b by linarith only [hxb]) (by norm_num) hbprodJK
  have hwcL0 : InWay c (nextOpening f K) := by rw [← hL]; exact hwcL
  have hret := returned_second_excludes_first hf hc hcmem hfK hcK hmK hwcL0
  have hfc3 : 3*f<c := hret.1
  have hKL : K<L := by rw [hL]; exact lt_nextOpening hf hfK
  have hLM : L<M := by rw [hM]; exact lt_nextOpening hc hwcL
  have hMN : M<N := by rw [hN]; exact lt_nextOpening hb hwbM
  have hfprodKL : f*(L-K)<1/4 := by rw [hL]; exact (opening_gap hf hfK).2
  have hcprodLM : c*(M-L)<1/4 := by rw [hM]; exact (opening_gap hc hwcL).2
  have hbprodMN : b*(N-M)<1/4 := by rw [hN]; exact (opening_gap hb hwbM).2
  have hxKL : x*(L-K)<(7/15)*(1/4) :=
    ratio_travel hKL (show x<(7/15)*f by linarith only [hxf]) (by norm_num) hfprodKL
  have hxLM : x*(M-L)<(7/45)*(1/4) :=
    ratio_travel hLM (show x<(7/45)*c by linarith only [hxf,hfc3]) (by norm_num) hcprodLM
  have hxMN : x*(N-M)<(1/3)*(1/4) :=
    ratio_travel hMN (show x<(1/3)*b by linarith only [hxb]) (by norm_num) hbprodMN
  have hcMN : c*(N-M)<(1/3)*(1/4) :=
    ratio_travel hMN (show c<(1/3)*b by linarith only [hcb]) (by norm_num) hbprodMN
  have hfLM : f*(M-L)<(1/3)*(1/4) :=
    ratio_travel hLM (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcprodLM
  have hfMN : f*(N-M)<(1/7)*(1/4) :=
    ratio_travel hMN (show f<(1/7)*b by linarith only [hfc3,hcb,hf]) (by norm_num) hbprodMN
  have hfLower : (15:ℝ)/7<f := by linarith only [hxf,hxlower]
  have hcLower : (45:ℝ)/7<c := by linarith only [hfLower,hfc3]
  have hLsmall : L-K<7/60 := gap_time hf hfprodKL (by linarith only [hfLower])
  have hMsmall : M-L<7/180 := gap_time hc hcprodLM (by linarith only [hcLower])
  have hNgap : N-M<1/76 := gap_time hb hbprodMN (by linarith only [hb19])
  exact ⟨hfc3, hJK.trans hKL, hLM, hMN,
    by linarith only [hKbounds.1,hKL,hLM,hMN],
    by linarith only [hKbounds.2,hLsmall,hMsmall,hNgap],
    by linarith only [hcMN],
    by linarith only [hfLM,hfMN],
    by linarith only [hxJK,hxKL,hxLM,hxMN]⟩

/-- The fresh-x step from the actual word's opening identities: c in way at
P (R = nextOpening c P), f in way at R (S = nextOpening f R), c in way at S
(T = nextOpening c S), x clear at S, in way at T, actually selected at T.
The selections at P, R and S are not premises here. -/
theorem actual_word_fresh_x
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N P R S T V : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hP : P=nextOpening y N)
    (hwcP : InWay c P) (hR : R=nextOpening c P)
    (hwfR : InWay f R) (hS : S=nextOpening f R)
    (hwcS : InWay c S) (hT : T=nextOpening c S)
    (hxS : ¬InWay x S) (hxT : InWay x T)
    (hV : V=nextOpening x T) (hmT : IsMove ds T V) :
    ∃ nx k mc : ℤ, 1/8<V ∧ x*J=(nx:ℝ)+1/8 ∧ S<T ∧ T<V ∧
      (nx:ℝ)+1≤(k:ℝ) ∧ 3/4<x*(T-J) ∧ 14*y<15*x ∧
      (k:ℝ)-1/8-7/180<x*S ∧ x*S≤(k:ℝ)-1/8 ∧
      (k:ℝ)-1/8<x*T ∧ x*T<(k:ℝ)-31/360 ∧
      x*V=(k:ℝ)+1/8 ∧ 19/90<x*(V-T) ∧ x*(V-T)<1/4 ∧
      c*T=(mc:ℝ)+1/8 ∧ 1/2<c*(V-T) ∧ (InWay c V → 3/4<c*(V-T)) ∧
      y*(V-P)<10/21 ∧ ¬InWay y T ∧ ¬InWay y V ∧ ¬InWay x V ∧
      (Fresh.Cascade.LonelyAt ds V ∨ ∃ r∈ds, InWay r V ∧
        IsMove ds V (nextOpening r V) ∧ r≠x ∧ r≠y ∧ (InWay r T → 3*x≤r)) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hx : 0<x := by linarith only [hxlower]
  have hy : 0<y := by linarith only [hmin y hymem]
  obtain ⟨hfc3,hJL,hLM,hMN,hNlo,_hNbound,_hcNM,_hfNL,hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  have hJN : J<N := hJL.trans (hLM.trans hMN)
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyPN : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  obtain ⟨ny,hny⟩ := own_phase hy hwyN
  have hyP : y*P=(ny:ℝ)+1/8 := by rw [hP]; exact hny
  have hPR : P<R := by rw [hR]; exact lt_nextOpening hc hwcP
  have hcRP : c*(R-P)<1/4 := by rw [hR]; exact (opening_gap hc hwcP).2
  have hRS : R<S := by rw [hS]; exact lt_nextOpening hf hwfR
  have hfSR : f*(S-R)<1/4 := by rw [hS]; exact (opening_gap hf hwfR).2
  obtain ⟨nx,hnx⟩ := own_phase hx hwxH
  have hxJ : x*J=(nx:ℝ)+1/8 := by rw [hJ]; exact hnx
  obtain ⟨k,mc,hST,hTV,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hxV,hxVlo,hxVT,
      hcT,hcVT,hcrec,hyVP,hyTc,hyVc,hxVc,hres⟩ :=
    fresh_x_selected_at_T hmin hc hf hx hy hfc3 hxf hJN hNP hPR hRS hxJ hxNJ
      hyPN hyP hcRP hfSR hwcS hT hxS hxT hV hmT
  have hVlo : 1/8<V := by linarith only [hNlo,hNP,hPR,hRS,hST,hTV]
  exact ⟨nx,k,mc,hVlo,hxJ,hST,hTV,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hxV,
    hxVlo,hxVT,hcT,hcVT,hcrec,hyVP,hyTc,hyVc,hxVc,hres⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms ratio_travel_le
#print axioms gap_time
#print axioms clear_after_phase
#print axioms recapture_window
#print axioms int_step
#print axioms slow_entry_after_fast_step
#print axioms retained_through_step
#print axioms fresh_x_entry_at_T
#print axioms fresh_x_selected_at_T
#print axioms chain_bounds
#print axioms actual_word_fresh_x

end N8Review.ClaudeTailNativeRecaptureMapDec4CoreV1
