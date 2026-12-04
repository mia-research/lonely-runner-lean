import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-FRESH-Y-RECAPTURE). NOT compiled here; root is the sole serial compiler.

Word (the accepted CoreV2 branch): f selected at K = nextOpening b J with c, f
both active at K; c active at L = nextOpening f K; M = nextOpening c L;
b active at M and N = nextOpening b M; y active at N, P = nextOpening y N;
c recaptured (in way) at P and actually selected, R = nextOpening c P.

* `retained_under_max` / `selected_step_dichotomy` (generic): after an actual
  selected step T -> nextOpening q T, every reader active at T and slower than
  3q is clear; the next selector is a reader that was clear at T (fresh entry
  during the step) or an active reader with 3q ≤ r.
* `fresh_entry_strip` (generic): a reader clear at T and in way at U with
  travel below g sat in the strip k - 1/8 - g < sT ≤ k - 1/8.
* `c_recapture_selected_step`: from the actual history, c's label advances
  (n_c + 1 ≤ m_c), 3/4 < c(P-M) and 8y < 3c are DERIVED; at R the readers c
  and y are clear (y(R-P) < 3/32 from y's own phase at P), f, x active at P
  are clear at R, f, x clear at P enter only from exact strips, the anchor (if
  a reading) is clear at P and enters at R only if P ≤ 7/8 < R; R is lonely or
  the actual selector r ≠ c, y satisfies (r in way at P -> 3c ≤ r).
* `c_then_b_step`: b actually selected at R keeps b, c, y clear at its opening
  and the dichotomy continues.
y's state at M and the low-face inequality are not used by these theorems.
-/

namespace N8Review.ClaudeTailFreshYRecaptureDec4CoreV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover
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

/-- Recapture after an own opening needs more than 3/4 of travel; restated
locally from the paid private `recapture_past_exit` (TailThirdHandoverV2). -/
private theorem recapture_window {s U V : ℝ} {k : ℤ} (hs : 0<s) (hUV : U<V)
    (hU : s*U=(k:ℝ)+1/8) (hw : InWay s V) : 3/4<s*(V-U) := by
  by_contra h
  have h' : s*(V-U)≤3/4 := le_of_not_gt h
  have hpos : 0<s*(V-U) := mul_pos hs (sub_pos.mpr hUV)
  exact (not_inWay_iff.mpr (clear_of_window k (by linarith only [hU,hpos])
    (by linarith only [hU,h']))) hw

private theorem threshold_reader {s y A N P ρ g0 : ℝ} {k : ℤ} (hs : 0<s)
    (hAP : A<P) (hNP : N<P) (hA : s*A=(k:ℝ)+1/8) (hgN : s*(N-A)≤g0)
    (hyprod : y*(P-N)<1/4) (hρ : 0<ρ) (hρg : ρ*(1/4)+g0≤3/4)
    (hw : InWay s P) : ρ*y<s := by
  have hrec := recapture_window hs hAP hA hw
  by_contra h
  have h' : s≤ρ*y := le_of_not_gt h
  have ht := ratio_travel_le hNP h' hρ hyprod
  linarith only [hrec,hgN,ht,hρg]

/-- The recaptured reader's window label has advanced past its own-opening
label. -/
private theorem label_advance {s A V : ℝ} {k m : ℤ} (hA : s*A=(k:ℝ)+1/8)
    (htrav : 3/4<s*(V-A)) (hm : |s*V-(m:ℝ)|<1/8) : (k:ℝ)+1≤(m:ℝ) := by
  have habs := abs_lt.mp hm
  have h1 : (k:ℝ)<(m:ℝ) := by linarith only [hA,htrav,habs.2]
  have h2 : k < m := by exact_mod_cast h1
  have h3 : k + 1 ≤ m := by omega
  exact_mod_cast h3

private theorem one_clear_le {P : ℝ} (hlo : 1/8≤P) (hhi : P≤7/8) : ¬InWay 1 P := by
  apply not_inWay_iff.mpr
  apply clear_of_window (0:ℤ)
  · norm_num; linarith only [hlo]
  · norm_num; linarith only [hhi]

private theorem one_inWay_of_window {P : ℝ} (hlo : 7/8<P) (hhi : P<9/8) :
    InWay 1 P := by
  have h := Fresh.Cascade.distInt_le (1*P) 1
  have hlt : |1*P-((1:ℤ):ℝ)|<1/8 := by
    rw [abs_lt]
    constructor <;> push_cast <;> linarith only [hlo,hhi]
  exact lt_of_le_of_lt h hlt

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

/-- The actual maximum dominates every active reader's opening; restated
locally from the paid private `captured_max` (TailThirdHandoverV2). -/
private theorem captured_max {ds : Finset ℝ} {T U s : ℝ}
    (hm : IsMove ds T U) (hs : s∈ds) (hw : InWay s T) : nextOpening s T≤U := by
  rcases hm with h | ⟨q,hq,hwq,he,hmax⟩
  · exact (h.1 s hs hw).elim
  · exact hmax s hs hw

/-- Retention under the actual maximum: a reader active at T and slower than
3q is clear at the selected opening nextOpening q T. -/
theorem retained_under_max {ds : Finset ℝ} {q s T : ℝ}
    (hq : 0<q) (hs : 0<s) (hsmem : s∈ds) (hwq : InWay q T) (hws : InWay s T)
    (hm : IsMove ds T (nextOpening q T)) (hsq : s<3*q) :
    ¬InWay s (nextOpening q T) := by
  have hOU : nextOpening s T≤nextOpening q T := captured_max hm hsmem hws
  have hTO : T<nextOpening s T := lt_nextOpening hs hws
  have hTU : T<nextOpening q T := lt_nextOpening hq hwq
  have hqprod := (opening_gap hq hwq).2
  have ht : s*(nextOpening q T-T)<3*(1/4) :=
    ratio_travel hTU hsq (by norm_num) hqprod
  rcases lt_or_eq_of_le hOU with hlt | heq
  · obtain ⟨k,hk⟩ := own_phase hs hws
    have hpos : 0<s*(nextOpening s T-T) := mul_pos hs (sub_pos.mpr hTO)
    exact clear_after_phase hs hlt hk (by linarith only [ht,hpos])
  · rw [← heq]
    exact not_inWay_at_nextOpening hs

/-- After an actual selected step, the next instant is lonely, or its actual
selector r ≠ q was clear at T (fresh entry) or satisfies 3q ≤ r. -/
theorem selected_step_dichotomy {ds : Finset ℝ}
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {q T : ℝ} (hq : 0<q) (hwq : InWay q T) (hm : IsMove ds T (nextOpening q T)) :
    Fresh.Cascade.LonelyAt ds (nextOpening q T) ∨
      ∃ r∈ds, InWay r (nextOpening q T) ∧
        IsMove ds (nextOpening q T) (nextOpening r (nextOpening q T)) ∧
        r≠q ∧ (InWay r T → 3*q≤r) := by
  rcases step_or_lonely ds (nextOpening q T) with hl | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl hl
  · refine Or.inr ⟨r,hr,hwr,hmr,?_,?_⟩
    · intro he
      subst r
      exact not_inWay_at_nextOpening hq hwr
    · intro hwrT
      by_contra hlt
      have hr0 : 0<r := by linarith only [hmin r hr]
      exact retained_under_max hq hr0 hr hwq hwrT hm (not_le.mp hlt) hwr

/-- A reader clear at T and in way at U with travel below g entered from the
strip k - 1/8 - g < sT ≤ k - 1/8; its next opening has phase k + 1/8. -/
theorem fresh_entry_strip {s T U g : ℝ} (hs : 0<s) (hTU : T<U)
    (hsT : ¬InWay s T) (hsU : InWay s U) (hgap : s*(U-T)<g) :
    ∃ k : ℤ, s*nextOpening s U=(k:ℝ)+1/8 ∧ (k:ℝ)-1/8-g<s*T ∧ s*T≤(k:ℝ)-1/8 := by
  obtain ⟨k,hk⟩ := exists_near_int hsU
  have habs := abs_lt.mp hk
  refine ⟨k,?_,?_,?_⟩
  · rw [nextOpening_eq hk]
    field_simp
  · linarith only [habs.1,hgap]
  · by_contra hcon
    have hc' : (k:ℝ)-1/8<s*T := not_le.mp hcon
    have hpos : 0<s*(U-T) := mul_pos hs (sub_pos.mpr hTU)
    have hlt : |s*T-(k:ℝ)|<1/8 :=
      abs_lt.mpr ⟨by linarith only [hc'], by linarith only [habs.2,hpos]⟩
    exact hsT (lt_of_le_of_lt (Fresh.Cascade.distInt_le (s*T) k) hlt)

/-- Local bounds of the actual word up to N = nextOpening b M. -/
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

/-- c recaptured at P = nextOpening y N and actually selected: the derived
recapture data and the state at R = nextOpening c P. -/
theorem c_recapture_selected_step
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N P : ℝ}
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
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P)) :
    ∃ R : ℝ, ∃ nc mc : ℤ, R=nextOpening c P ∧ IsMove ds P R ∧ P<R ∧
      R-P<7/180 ∧ 1/8<P ∧ R<2869/4332+7/60+7/180+1/76+1/4+7/180 ∧
      c*M=(nc:ℝ)+1/8 ∧ c*R=(mc:ℝ)+1/8 ∧ (nc:ℝ)+1≤(mc:ℝ) ∧
      3/4<c*(P-M) ∧ 8*y<3*c ∧ y*(R-P)<3/32 ∧
      ¬InWay c R ∧ ¬InWay y R ∧
      (InWay f P → ¬InWay f R) ∧ (InWay x P → ¬InWay x R) ∧
      ((1:ℝ)∈ds → ¬InWay 1 P) ∧
      (¬InWay f P → InWay f R → ∃ k : ℤ, (k:ℝ)-1/8-1/12<f*P ∧ f*P≤(k:ℝ)-1/8) ∧
      (¬InWay x P → InWay x R → ∃ k : ℤ, (k:ℝ)-1/8-7/180<x*P ∧ x*P≤(k:ℝ)-1/8) ∧
      (¬InWay 1 P → InWay 1 R → P≤7/8 ∧ 7/8<R) ∧
      (Fresh.Cascade.LonelyAt ds R ∨ ∃ r∈ds, InWay r R ∧
        IsMove ds R (nextOpening r R) ∧ r≠c ∧ r≠y ∧ (InWay r P → 3*c≤r)) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hx : 0<x := by linarith only [hxlower]
  have hy1 := hmin y hymem
  have hy : 0<y := by linarith only [hy1]
  obtain ⟨hfc3,_hJL,_hLM,hMN,hNlo,hNbound,hcNM,_hfNL,_hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  have hcLower : (45:ℝ)/7<c := by linarith only [hfc3,hxf,hxlower]
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyprod : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  have h1y : 1*(P-N)≤y*(P-N) := mul_le_mul_of_nonneg_right hy1 (sub_pos.mpr hNP).le
  have hPN : P-N<1/4 := by linarith only [h1y,hyprod]
  have hPlo : 1/8<P := by linarith only [hNlo,hNP]
  have hPhi : P<2869/4332+7/60+7/180+1/76+1/4 := by linarith only [hNbound,hPN]
  obtain ⟨nc,hnc⟩ := own_phase hc hwcL
  have hcMphase : c*M=(nc:ℝ)+1/8 := by rw [hM]; exact hnc
  have hMP : M<P := hMN.trans hNP
  have hrec : 3/4<c*(P-M) := recapture_window hc hMP hcMphase hwcP
  have hcy8' : (8/3)*y<c := threshold_reader hc hMP hNP hcMphase hcNM.le hyprod
    (by norm_num : (0:ℝ)<8/3) (by norm_num) hwcP
  have hcy8 : 8*y<3*c := by linarith only [hcy8']
  obtain ⟨R,hR⟩ : ∃ R : ℝ, R=nextOpening c P := ⟨_,rfl⟩
  have hPR : P<R := by rw [hR]; exact lt_nextOpening hc hwcP
  have hcprod : c*(R-P)<1/4 := by rw [hR]; exact (opening_gap hc hwcP).2
  have hRgap : R-P<7/180 := gap_time hc hcprod (by linarith only [hcLower])
  have hRhi : R<2869/4332+7/60+7/180+1/76+1/4+7/180 := by
    linarith only [hPhi,hRgap]
  obtain ⟨mc,hmc⟩ := exists_near_int hwcP
  have hcRphase : c*R=(mc:ℝ)+1/8 := by
    rw [hR, nextOpening_eq hmc]
    field_simp
  have hadv : (nc:ℝ)+1≤(mc:ℝ) := label_advance hcMphase hrec hmc
  obtain ⟨ny,hny⟩ := own_phase hy hwyN
  have hyPphase : y*P=(ny:ℝ)+1/8 := by rw [hP]; exact hny
  have hyRP : y*(R-P)<(3/8)*(1/4) :=
    ratio_travel hPR (show y<(3/8)*c by linarith only [hcy8]) (by norm_num) hcprod
  have hyR : ¬InWay y R :=
    clear_after_phase hy hPR hyPphase (by linarith only [hyRP])
  have hcR : ¬InWay c R := by rw [hR]; exact not_inWay_at_nextOpening hc
  have hmPR : IsMove ds P R := by rw [hR]; exact hmP
  have hfret : InWay f P → ¬InWay f R := fun hw => by
    rw [hR]
    exact retained_under_max hc hf hfmem hwcP hw hmP (by linarith only [hfc3,hc])
  have hxret : InWay x P → ¬InWay x R := fun hw => by
    rw [hR]
    exact retained_under_max hc hx hxmem hwcP hw hmP (by linarith only [hfc3,hxf,hc])
  have h1P : (1:ℝ)∈ds → ¬InWay 1 P := by
    intro h1 hw1
    have hP78 : 7/8<P := by
      by_contra hle
      exact one_clear_le hPlo.le (le_of_not_gt hle) hw1
    have hret := retained_under_max hc one_pos h1 hwcP hw1 hmP
      (by linarith only [hcLower])
    rw [← hR] at hret
    exact hret (one_inWay_of_window (by linarith only [hP78,hPR])
      (by linarith only [hRhi]))
  have hfPR : f*(R-P)<(1/3)*(1/4) :=
    ratio_travel hPR (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcprod
  have hxPR : x*(R-P)<(7/45)*(1/4) :=
    ratio_travel hPR (show x<(7/45)*c by linarith only [hfc3,hxf]) (by norm_num) hcprod
  have hfstrip : ¬InWay f P → InWay f R →
      ∃ k : ℤ, (k:ℝ)-1/8-1/12<f*P ∧ f*P≤(k:ℝ)-1/8 := by
    intro h0 hw
    obtain ⟨k,_,hk1,hk2⟩ := fresh_entry_strip hf hPR h0 hw
      (show f*(R-P)<1/12 by linarith only [hfPR])
    exact ⟨k,hk1,hk2⟩
  have hxstrip : ¬InWay x P → InWay x R →
      ∃ k : ℤ, (k:ℝ)-1/8-7/180<x*P ∧ x*P≤(k:ℝ)-1/8 := by
    intro h0 hw
    obtain ⟨k,_,hk1,hk2⟩ := fresh_entry_strip hx hPR h0 hw
      (show x*(R-P)<7/180 by linarith only [hxPR])
    exact ⟨k,hk1,hk2⟩
  have h1fresh : ¬InWay 1 P → InWay 1 R → P≤7/8 ∧ 7/8<R := by
    intro h0 hwR
    constructor
    · by_contra hgt
      exact h0 (one_inWay_of_window (not_le.mp hgt) (by linarith only [hPhi]))
    · by_contra hle
      exact one_clear_le (by linarith only [hPlo,hPR]) (le_of_not_gt hle) hwR
  have hdich := selected_step_dichotomy hmin hc hwcP hmP
  rw [← hR] at hdich
  have hres : Fresh.Cascade.LonelyAt ds R ∨ ∃ r∈ds, InWay r R ∧
      IsMove ds R (nextOpening r R) ∧ r≠c ∧ r≠y ∧ (InWay r P → 3*c≤r) := by
    rcases hdich with hl | ⟨r,hr,hwr,hmr,hrc,hrP⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrc,?_,hrP⟩
      intro he
      subst r
      exact hyR hwr
  exact ⟨R,nc,mc,hR,hmPR,hPR,hRgap,hPlo,hRhi,hcMphase,hcRphase,hadv,hrec,hcy8,
    by linarith only [hyRP],hcR,hyR,hfret,hxret,h1P,hfstrip,hxstrip,h1fresh,hres⟩

/-- b actually selected at R = nextOpening c P: its opening Q keeps b, c and
y clear (y from its own phase at P, c from its own phase at R), and the
dichotomy continues at Q. -/
theorem c_then_b_step {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c y P R : ℝ} {ny mc : ℤ}
    (hb19 : 19<b) (hcb : 3*c<b) (hc : 0<c) (hy : 0<y) (hcy8 : 8*y<3*c)
    (hPR : P<R) (hyPphase : y*P=(ny:ℝ)+1/8) (hyRP : y*(R-P)<3/32)
    (hcRphase : c*R=(mc:ℝ)+1/8)
    (hwbR : InWay b R) (hmR : IsMove ds R (nextOpening b R)) :
    ∃ Q : ℝ, Q=nextOpening b R ∧ IsMove ds R Q ∧ R<Q ∧ Q-R<1/76 ∧
      ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay y Q ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧ r≠b ∧ r≠c ∧ r≠y ∧
        (InWay r R → 3*b≤r)) := by
  have hb : 0<b := by linarith only [hb19]
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q=nextOpening b R := ⟨_,rfl⟩
  have hRQ : R<Q := by rw [hQ]; exact lt_nextOpening hb hwbR
  have hbprod : b*(Q-R)<1/4 := by rw [hQ]; exact (opening_gap hb hwbR).2
  have hgap : Q-R<1/76 := gap_time hb hbprod (by linarith only [hb19])
  have hyQR : y*(Q-R)<(1/3)*(1/4) :=
    ratio_travel hRQ (show y<(1/3)*b by linarith only [hcy8,hcb,hb]) (by norm_num) hbprod
  have hcQR : c*(Q-R)<(1/3)*(1/4) :=
    ratio_travel hRQ (show c<(1/3)*b by linarith only [hcb]) (by norm_num) hbprod
  have hyQ : ¬InWay y Q :=
    clear_after_phase hy (hPR.trans hRQ) hyPphase (by linarith only [hyRP,hyQR])
  have hcQ : ¬InWay c Q := clear_after_phase hc hRQ hcRphase (by linarith only [hcQR])
  have hbQ : ¬InWay b Q := by rw [hQ]; exact not_inWay_at_nextOpening hb
  have hmQ : IsMove ds R Q := by rw [hQ]; exact hmR
  have hdich := selected_step_dichotomy hmin hb hwbR hmR
  rw [← hQ] at hdich
  refine ⟨Q,hQ,hmQ,hRQ,hgap,hbQ,hcQ,hyQ,?_⟩
  rcases hdich with hl | ⟨r,hr,hwr,hmr,hrb,hrR⟩
  · exact Or.inl hl
  · have hrc : r≠c := by intro he; subst r; exact hcQ hwr
    have hry : r≠y := by intro he; subst r; exact hyQ hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hrb,hrc,hry,hrR⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms ratio_travel_le
#print axioms gap_time
#print axioms clear_after_phase
#print axioms recapture_window
#print axioms threshold_reader
#print axioms label_advance
#print axioms one_clear_le
#print axioms one_inWay_of_window
#print axioms step_or_lonely
#print axioms captured_max
#print axioms retained_under_max
#print axioms selected_step_dichotomy
#print axioms fresh_entry_strip
#print axioms chain_bounds
#print axioms c_recapture_selected_step
#print axioms c_then_b_step

end N8Review.ClaudeTailFreshYRecaptureDec4CoreV2
