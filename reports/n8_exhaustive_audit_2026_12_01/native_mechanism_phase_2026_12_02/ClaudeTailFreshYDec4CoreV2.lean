import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-FRESH-Y-HIGH). NOT compiled here; root is the sole serial compiler.

Word (the accepted CoreV2 branch): f selected at K = nextOpening b J with c, f
both active at K; c active again at L = nextOpening f K; c selected L → M =
nextOpening c L; b selected M → N = nextOpening b M; an outsider y active at N
and actually selected, P = nextOpening y N.

* `fresh_y_three_facet` (b < 3y, which contains y ≥ b): at P the readers b, c,
  f, x, y and the anchor 1 are all clear, 1/8 < P < 7/8, and P is lonely or an
  actual new selector lies outside {1,b,c,f,x,y}. Local bounds for the named
  moves only: K < 151/228, L-K < 7/60, M-L < 7/180, N-M < 1/76, P-N < 3/76.
  Old-reader clearance uses each reader's own-opening phase (x at J, f at L,
  c at M, b at N) and local travel sums.
* `fresh_y_ge_b_facet`: the y ≥ b corollary.
* `fresh_low_entry` (3y ≤ b, y clear at M, active at N): the exact entry
  feature of the low face, which is NOT resolved here; see the report.
The core does not use y's state at M in the facet, and assumes no tail state;
lonely alternatives are explicit.
-/

namespace N8Review.ClaudeTailFreshYDec4CoreV2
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

private theorem one_clear {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) : ¬InWay 1 P := by
  apply not_inWay_iff.mpr
  apply clear_of_window (0:ℤ)
  · norm_num; linarith only [hlo]
  · norm_num; linarith only [hhi]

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

/-- With the six named readers clear at P, P is lonely or selects a reader
outside {1,b,c,f,x,y}. -/
private theorem resolve_six {ds : Finset ℝ} {b c f x y P : ℝ}
    (hbP : ¬InWay b P) (hcP : ¬InWay c P) (hfP : ¬InWay f P)
    (hxP : ¬InWay x P) (hyP : ¬InWay y P) (h1P : ¬InWay 1 P) :
    Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
      IsMove ds P (nextOpening r P) ∧
      r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y := by
  rcases step_or_lonely ds P with h | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl h
  · have hr1 : r≠1 := by intro he; subst r; exact h1P hwr
    have hrb : r≠b := by intro he; subst r; exact hbP hwr
    have hrc : r≠c := by intro he; subst r; exact hcP hwr
    have hrf : r≠f := by intro he; subst r; exact hfP hwr
    have hrx : r≠x := by intro he; subst r; exact hxP hwr
    have hry : r≠y := by intro he; subst r; exact hyP hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hr1,hrb,hrc,hrf,hrx,hry⟩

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

/-- Fresh y selected at N with b < 3y: the actual y opening P clears all six
named readers and lies in (1/8,7/8); P is lonely or selects a reader outside
{1,b,c,f,x,y}. -/
theorem fresh_y_three_facet
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hy3 : b<3*y) :
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧ P<7/8 ∧
      ¬InWay b P ∧ ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ¬InWay 1 P ∧
      (Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
        IsMove ds P (nextOpening r P) ∧
        r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y) := by
  have hb1 := hmin b hbmem
  have hc1 := hmin c hcmem
  have hf1 := hmin f hfmem
  have hxlower := hmin x hxmem
  have hb : 0<b := by linarith only [hb1]
  have hc : 0<c := by linarith only [hc1]
  have hf : 0<f := by linarith only [hf1]
  have hx : 0<x := by linarith only [hxlower]
  have hy : 0<y := by linarith only [hb19,hy3]
  obtain ⟨_hfc3,hJL,hLM,hMN,hNlo,hNbound,hcNM,hfNL,hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P=nextOpening y N := ⟨_,rfl⟩
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyprod : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  have hPgap : P-N<3/76 := gap_time hy hyprod (by linarith only [hb19,hy3])
  have hPhi : P<7/8 := by linarith only [hNbound,hPgap]
  have hPlo : 1/8<P := by linarith only [hNlo,hNP]
  -- own-opening phases: x at J, f at L, c at M, b at N
  obtain ⟨NX,hNX⟩ := own_phase hx hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ]; exact hNX
  obtain ⟨NF,hNF⟩ := own_phase hf hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by rw [hL]; exact hNF
  obtain ⟨NC,hNC⟩ := own_phase hc hwcL
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM]; exact hNC
  obtain ⟨NB,hNB⟩ := own_phase hb hwbM
  have hbNphase : b*N=(NB:ℝ)+1/8 := by rw [hN]; exact hNB
  -- travel N → P, timed by y
  have hbP : ¬InWay b P := by
    have ht := ratio_travel hNP (show b<3*y by linarith only [hy3]) (by norm_num) hyprod
    exact clear_after_phase hb hNP hbNphase (by linarith only [ht])
  have hcP : ¬InWay c P := by
    have ht := ratio_travel hNP (show c<1*y by linarith only [hcb,hy3]) (by norm_num) hyprod
    exact clear_after_phase hc (hMN.trans hNP) hcMphase (by linarith only [ht,hcNM])
  have hfP : ¬InWay f P := by
    have ht := ratio_travel hNP (show f<(3/7)*y by linarith only [hfc,hcb,hy3])
      (by norm_num) hyprod
    exact clear_after_phase hf (hLM.trans (hMN.trans hNP)) hfLphase
      (by linarith only [ht,hfNL])
  have hxP : ¬InWay x P := by
    have ht := ratio_travel hNP (show x<1*y by linarith only [hxb,hy3]) (by norm_num) hyprod
    exact clear_after_phase hx (hJL.trans (hLM.trans (hMN.trans hNP))) hxJphase
      (by linarith only [ht,hxNJ])
  have hyP : ¬InWay y P := by rw [hP]; exact not_inWay_at_nextOpening hy
  have h1P : ¬InWay 1 P := one_clear hPlo hPhi
  have hmNP : IsMove ds N P := by rw [hP]; exact hmN
  exact ⟨P,hP,hmNP,hPlo,hPhi,hbP,hcP,hfP,hxP,hyP,h1P,
    resolve_six hbP hcP hfP hxP hyP h1P⟩

/-- The requested high facet y ≥ b, as a corollary of the b < 3y facet. -/
theorem fresh_y_ge_b_facet
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hyb : b≤y) :
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧ P<7/8 ∧
      ¬InWay b P ∧ ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ¬InWay 1 P ∧
      (Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
        IsMove ds P (nextOpening r P) ∧
        r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y) :=
  fresh_y_three_facet hmin hbmem hcmem hfmem hxmem hb19 hcb hfc hxf hxb
    hHlo hHhi hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN hwyN hmN
    (by linarith only [hyb,hb19])

/-- Entry shape of a reader clear at M and active at N with travel below g
between them (g ≤ 1/4): with k its window integer at N,
k - 1/8 - g < y·M ≤ k - 1/8, and its next opening is at phase k + 1/8. -/
private theorem entry_shape {y M N g : ℝ} (hy : 0<y) (hMN : M<N)
    (hyM : ¬InWay y M) (hyN : InWay y N) (hgap : y*(N-M)<g) :
    ∃ k : ℤ, y*nextOpening y N=(k:ℝ)+1/8 ∧
      (k:ℝ)-1/8-g<y*M ∧ y*M≤(k:ℝ)-1/8 := by
  obtain ⟨k,hk⟩ := exists_near_int hyN
  have habs := abs_lt.mp hk
  refine ⟨k,?_,?_,?_⟩
  · rw [nextOpening_eq hk]
    field_simp
  · linarith only [habs.1,hgap]
  · by_contra hcon
    have hc' : (k:ℝ)-1/8<y*M := lt_of_not_ge hcon
    have hpos : 0<y*(N-M) := mul_pos hy (sub_pos.mpr hMN)
    have hlt : |y*M-(k:ℝ)|<1/8 :=
      abs_lt.mpr ⟨by linarith only [hc'], by linarith only [habs.2,hpos]⟩
    exact hyM (lt_of_le_of_lt (Fresh.Cascade.distInt_le (y*M) k) hlt)

/-- The low face 3y ≤ b, entry feature only (not resolved): y, clear at
M = nextOpening c L and active at N = nextOpening b M, entered its window
within travel 1/12 before N; its opening P = nextOpening y N has phase k + 1/8,
and P - N < 1/(4y) is the only bound on the y step. -/
theorem fresh_low_entry {b y M N : ℝ} (hb : 0<b) (hy : 0<y) (hyb3 : 3*y≤b)
    (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hyM : ¬InWay y M) (hyN : InWay y N) :
    y*(N-M)<1/12 ∧ 0<nextOpening y N-N ∧ y*(nextOpening y N-N)<1/4 ∧
    ∃ k : ℤ, y*nextOpening y N=(k:ℝ)+1/8 ∧
      (k:ℝ)-1/8-1/12<y*M ∧ y*M≤(k:ℝ)-1/8 := by
  have hMN : M<N := by rw [hN]; exact lt_nextOpening hb hwbM
  have hbprod : b*(N-M)<1/4 := by rw [hN]; exact (opening_gap hb hwbM).2
  have hd : 0<N-M := sub_pos.mpr hMN
  have h1 : (3*y)*(N-M)≤b*(N-M) := mul_le_mul_of_nonneg_right hyb3 hd.le
  have hyprod : y*(N-M)<1/12 := by linarith only [h1,hbprod]
  have hshape := entry_shape hy hMN hyM hyN hyprod
  have hgapP := opening_gap hy hyN
  exact ⟨hyprod,hgapP.1,hgapP.2,hshape⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms gap_time
#print axioms clear_after_phase
#print axioms one_clear
#print axioms step_or_lonely
#print axioms resolve_six
#print axioms chain_bounds
#print axioms fresh_y_three_facet
#print axioms fresh_y_ge_b_facet
#print axioms entry_shape
#print axioms fresh_low_entry

end N8Review.ClaudeTailFreshYDec4CoreV2
