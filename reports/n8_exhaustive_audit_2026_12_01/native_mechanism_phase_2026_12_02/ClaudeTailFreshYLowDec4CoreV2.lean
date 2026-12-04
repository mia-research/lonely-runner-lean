import TailKFreshReaderRollingDec3V8

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-FRESH-Y-LOW). NOT compiled here; root is the sole serial compiler.

Word (the accepted CoreV2 branch): f selected at K = nextOpening b J with c, f
both active at K; c active at L = nextOpening f K; M = nextOpening c L;
b active at M and N = nextOpening b M; y CLEAR at M, active at N and actually
selected, P = nextOpening y N; low face 3y ≤ b.

* `fresh_low_P_state` (whole low face): the exact entry strip
  n - 1/8 < yN < n - 1/24, yP = n + 1/8, 1/6 < y(P-N) < 1/4; b has travelled
  more than 1/2 since its own opening at N, and if b is in way at P it has
  travelled more than 3/4; the anchor is in way at P only if 7/8 < P; P is
  lonely or an actual step selects r ≠ y.
* `fresh_y_recapture_thresholds` (any y active at N): an old reader is in way
  at P only above an exact speed ratio to y: b only if 3y < b, c only if
  8y < 3c, f only if 53y < 21f, x only if 77y < 45x, the anchor only if
  301y < 1710.
* `fresh_y_wide_P` (3c ≤ 8y): c, f, x, y clear at P; P lonely or an actual
  step selects r ∉ {c,f,x,y}.
* `low_b_step_retains_y`: if b is in way at P and actually selected,
  Q = nextOpening b P keeps b and y clear, y(Q-P) < 1/12.
* `retained_by_selector`: any actual selector r at P with y < 3r keeps y
  clear at its opening.
* `fresh_low_mid_facet` (c ≤ y, 3y ≤ b): c, f, x, y, 1 clear at P < 595/684;
  P lonely, or an actual selector outside {1,b,c,f,x,y}, or b selected and at
  Q < 151/171 the readers b, c, f, x, y are clear and Q is lonely or selects a
  reader outside {b,c,f,x,y}, the anchor only if 7/8 < Q.
The sub-face 8y < 3c (recapture of c, f or x possible) and the continuation
of 3c ≤ 8y < 8c beyond P are NOT resolved here (see the report).
-/

namespace N8Review.ClaudeTailFreshYLowDec4CoreV2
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

/-- Recapture after an own opening needs more than 3/4 of travel (the clear
window [k+1/8, k+7/8]); restated locally from the paid private
`recapture_past_exit` pattern (TailFreshOutsiderRollingDec3V4). -/
private theorem recapture_window {s U V : ℝ} {k : ℤ} (hs : 0<s) (hUV : U<V)
    (hU : s*U=(k:ℝ)+1/8) (hw : InWay s V) : 3/4<s*(V-U) := by
  by_contra h
  have h' : s*(V-U)≤3/4 := le_of_not_gt h
  have hpos : 0<s*(V-U) := mul_pos hs (sub_pos.mpr hUV)
  exact (not_inWay_iff.mpr (clear_of_window k (by linarith only [hU,hpos])
    (by linarith only [hU,h']))) hw

/-- A reader with own phase at A, travel at most g0 over (A,N], recaptured at
P during the y step (y(P-N) < 1/4), is faster than ρy whenever
ρ/4 + g0 ≤ 3/4. -/
private theorem threshold_reader {s y A N P ρ g0 : ℝ} {k : ℤ} (hs : 0<s)
    (hAP : A<P) (hNP : N<P) (hA : s*A=(k:ℝ)+1/8) (hgN : s*(N-A)≤g0)
    (hyprod : y*(P-N)<1/4) (hρ : 0<ρ) (hρg : ρ*(1/4)+g0≤3/4)
    (hw : InWay s P) : ρ*y<s := by
  have hrec := recapture_window hs hAP hA hw
  by_contra h
  have h' : s≤ρ*y := le_of_not_gt h
  have ht := ratio_travel_le hNP h' hρ hyprod
  linarith only [hrec,hgN,ht,hρg]

private theorem one_clear_le {P : ℝ} (hlo : 1/8≤P) (hhi : P≤7/8) : ¬InWay 1 P := by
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

/-- Entry of a reader clear at M and active at N: with k its window integer
at N, k - 1/8 < yN, yM ≤ k - 1/8, and its opening has phase k + 1/8. -/
private theorem entry_shape {y M N : ℝ} (hy : 0<y) (hMN : M<N)
    (hyM : ¬InWay y M) (hyN : InWay y N) :
    ∃ k : ℤ, y*nextOpening y N=(k:ℝ)+1/8 ∧ (k:ℝ)-1/8<y*N ∧ y*M≤(k:ℝ)-1/8 := by
  obtain ⟨k,hk⟩ := exists_near_int hyN
  have habs := abs_lt.mp hk
  refine ⟨k,?_,?_,?_⟩
  · rw [nextOpening_eq hk]
    field_simp
  · linarith only [habs.1]
  · by_contra hcon
    have hc' : (k:ℝ)-1/8<y*M := not_le.mp hcon
    have hpos : 0<y*(N-M) := mul_pos hy (sub_pos.mpr hMN)
    have hlt : |y*M-(k:ℝ)|<1/8 :=
      abs_lt.mpr ⟨by linarith only [hc'], by linarith only [habs.2,hpos]⟩
    exact hyM (lt_of_le_of_lt (Fresh.Cascade.distInt_le (y*M) k) hlt)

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

/-- Whole low face 3y ≤ b, y clear at M, active and selected at N: the state
at the actual y opening P. -/
theorem fresh_low_P_state
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hyM : ¬InWay y M) (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hyb3 : 3*y≤b) :
    ∃ P : ℝ, ∃ n : ℤ, P=nextOpening y N ∧ IsMove ds N P ∧ N<P ∧ 1/8<P ∧
      P<2869/4332+7/60+7/180+1/76+1/4 ∧
      (n:ℝ)-1/8<y*N ∧ y*N<(n:ℝ)-1/24 ∧ y*P=(n:ℝ)+1/8 ∧
      1/6<y*(P-N) ∧ y*(P-N)<1/4 ∧ 1/2<b*(P-N) ∧
      ¬InWay y P ∧ (InWay b P → 3/4<b*(P-N)) ∧ (InWay 1 P → 7/8<P) ∧
      (Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
        IsMove ds P (nextOpening r P) ∧ r≠y) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hy1 := hmin y hymem
  have hy : 0<y := by linarith only [hy1]
  obtain ⟨_hfc3,_hJL,_hLM,hMN,hNlo,hNbound,_hcNM,_hfNL,_hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  have hbprodMN : b*(N-M)<1/4 := by rw [hN]; exact (opening_gap hb hwbM).2
  have hyNM : y*(N-M)<(1/3)*(1/4) :=
    ratio_travel_le hMN (show y≤(1/3)*b by linarith only [hyb3]) (by norm_num) hbprodMN
  obtain ⟨n,hyPphase0,hyNlo,hyMhi⟩ := entry_shape hy hMN hyM hwyN
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P=nextOpening y N := ⟨_,rfl⟩
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyPphase : y*P=(n:ℝ)+1/8 := by rw [hP]; exact hyPphase0
  have hyNhi : y*N<(n:ℝ)-1/24 := by linarith only [hyMhi,hyNM]
  have hyPN_lo : 1/6<y*(P-N) := by linarith only [hyPphase,hyNhi]
  have hyPN_hi : y*(P-N)<1/4 := by linarith only [hyPphase,hyNlo]
  have hd : 0<P-N := sub_pos.mpr hNP
  have hb3 : (3*y)*(P-N)≤b*(P-N) := mul_le_mul_of_nonneg_right hyb3 hd.le
  have hbPN : 1/2<b*(P-N) := by linarith only [hb3,hyPN_lo]
  have h1y : 1*(P-N)≤y*(P-N) := mul_le_mul_of_nonneg_right hy1 hd.le
  have hPgap : P-N<1/4 := by linarith only [h1y,hyPN_hi]
  obtain ⟨nb,hnb⟩ := own_phase hb hwbM
  have hbNphase : b*N=(nb:ℝ)+1/8 := by rw [hN]; exact hnb
  have hyP : ¬InWay y P := by rw [hP]; exact not_inWay_at_nextOpening hy
  have hbrec : InWay b P → 3/4<b*(P-N) := fun hw => recapture_window hb hNP hbNphase hw
  have hPlo : 1/8<P := by linarith only [hNlo,hNP]
  have h1rec : InWay 1 P → 7/8<P := by
    intro hw
    by_contra hle
    exact one_clear_le hPlo.le (le_of_not_gt hle) hw
  have hmNP : IsMove ds N P := by rw [hP]; exact hmN
  have hres : Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
      IsMove ds P (nextOpening r P) ∧ r≠y := by
    rcases step_or_lonely ds P with h | ⟨r,hr,hwr,hmr⟩
    · exact Or.inl h
    · refine Or.inr ⟨r,hr,hwr,hmr,?_⟩
      intro he; subst r; exact hyP hwr
  exact ⟨P,n,hP,hmNP,hNP,hPlo,by linarith only [hNbound,hPgap],
    hyNlo,hyNhi,hyPphase,hyPN_lo,hyPN_hi,hbPN,hyP,hbrec,h1rec,hres⟩

/-- Any y active at N: an old reader is in way at P = nextOpening y N only
above an exact speed ratio to y (each from its own-opening phase and the
recapture window). -/
theorem fresh_y_recapture_thresholds
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) :
    ∃ P : ℝ, P=nextOpening y N ∧
      (InWay b P → 3*y<b) ∧ (InWay c P → 8*y<3*c) ∧
      (InWay f P → 53*y<21*f) ∧ (InWay x P → 77*y<45*x) ∧
      (InWay 1 P → 301*y<1710) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hx : 0<x := by linarith only [hxlower]
  have hy : 0<y := by linarith only [hmin y hymem]
  obtain ⟨_hfc3,hJL,hLM,hMN,hNlo,hNbound,hcNM,hfNL,hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P=nextOpening y N := ⟨_,rfl⟩
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyprod : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  obtain ⟨NX,hNX⟩ := own_phase hx hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ]; exact hNX
  obtain ⟨NF,hNF⟩ := own_phase hf hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by rw [hL]; exact hNF
  obtain ⟨NC,hNC⟩ := own_phase hc hwcL
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM]; exact hNC
  obtain ⟨NB,hNB⟩ := own_phase hb hwbM
  have hbNphase : b*N=(NB:ℝ)+1/8 := by rw [hN]; exact hNB
  have hMP : M<P := hMN.trans hNP
  have hLP : L<P := hLM.trans hMP
  have hJP : J<P := hJL.trans hLP
  refine ⟨P,hP,?_,?_,?_,?_,?_⟩
  · intro hw
    have h := threshold_reader hb hNP hNP hbNphase
      (show b*(N-N)≤(0:ℝ) from le_of_eq (by ring)) hyprod
      (by norm_num : (0:ℝ)<3) (by norm_num) hw
    linarith only [h]
  · intro hw
    have h := threshold_reader hc hMP hNP hcMphase hcNM.le hyprod
      (by norm_num : (0:ℝ)<8/3) (by norm_num) hw
    linarith only [h]
  · intro hw
    have h := threshold_reader hf hLP hNP hfLphase hfNL.le hyprod
      (by norm_num : (0:ℝ)<53/21) (by norm_num) hw
    linarith only [h]
  · intro hw
    have h := threshold_reader hx hJP hNP hxJphase hxNJ.le hyprod
      (by norm_num : (0:ℝ)<77/45) (by norm_num) hw
    linarith only [h]
  · intro hw
    have hP78 : 7/8<P := by
      by_contra hle
      exact one_clear_le (by linarith only [hNlo,hNP]) (le_of_not_gt hle) hw
    by_contra hcon
    have hy' : 1710/301≤y := by
      have h0 : (1710:ℝ)≤301*y := le_of_not_gt hcon
      linarith only [h0]
    have hd : 0<P-N := sub_pos.mpr hNP
    have hm := mul_le_mul_of_nonneg_right hy' hd.le
    linarith only [hm,hyprod,hNbound,hP78]

/-- 3c ≤ 8y (any y active and selected at N): c, f, x and y are clear at
P = nextOpening y N; P is lonely or an actual step selects r ∉ {c,f,x,y};
b can be in way at P only if 3y < b, the anchor only if 301y < 1710. -/
theorem fresh_y_wide_P
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hcy8 : 3*c≤8*y) :
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧
      ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      (InWay b P → 3*y<b) ∧ (InWay 1 P → 301*y<1710) ∧
      (Fresh.Cascade.LonelyAt ds P ∨ ∃ r∈ds, InWay r P ∧
        IsMove ds P (nextOpening r P) ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hy : 0<y := by linarith only [hmin y hymem]
  have hfc3 := (chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN).1
  obtain ⟨P,hP,hbT,hcT,hfT,hxT,h1T⟩ :=
    fresh_y_recapture_thresholds hmin hbmem hcmem hfmem hxmem hymem
      hb19 hcb hxf hxb hHlo hHhi hwxH hJ hwBJ hK hcK hfK hmK hL hwcL
      hM hwbM hN hwyN
  have hcP : ¬InWay c P := fun hw => by
    have h := hcT hw
    linarith only [h,hcy8]
  have hfP : ¬InWay f P := fun hw => by
    have h := hfT hw
    linarith only [h,hcy8,hfc3,hy]
  have hxP : ¬InWay x P := fun hw => by
    have h := hxT hw
    linarith only [h,hcy8,hfc3,hxf,hy]
  have hyP : ¬InWay y P := by rw [hP]; exact not_inWay_at_nextOpening hy
  have hmNP : IsMove ds N P := by rw [hP]; exact hmN
  refine ⟨P,hP,hmNP,hcP,hfP,hxP,hyP,hbT,h1T,?_⟩
  rcases step_or_lonely ds P with hl | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl hl
  · have hrc : r≠c := by intro he; subst r; exact hcP hwr
    have hrf : r≠f := by intro he; subst r; exact hfP hwr
    have hrx : r≠x := by intro he; subst r; exact hxP hwr
    have hry : r≠y := by intro he; subst r; exact hyP hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hrc,hrf,hrx,hry⟩

/-- b in way at P and actually selected: its opening Q keeps b and y clear,
with y(Q-P) < 1/12 from 3y ≤ b and y's own phase n + 1/8 at P. -/
theorem low_b_step_retains_y {ds : Finset ℝ} {b y P : ℝ} {n : ℤ}
    (hb : 0<b) (hy : 0<y) (hb19 : 19<b) (hyb3 : 3*y≤b)
    (hyP : y*P=(n:ℝ)+1/8) (hwbP : InWay b P)
    (hmP : IsMove ds P (nextOpening b P)) :
    ∃ Q : ℝ, Q=nextOpening b P ∧ IsMove ds P Q ∧ P<Q ∧ Q-P<1/76 ∧
      b*(Q-P)<1/4 ∧ y*(Q-P)<1/12 ∧ (n:ℝ)+1/8<y*Q ∧ y*Q<(n:ℝ)+5/24 ∧
      ¬InWay b Q ∧ ¬InWay y Q := by
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q=nextOpening b P := ⟨_,rfl⟩
  have hPQ : P<Q := by rw [hQ]; exact lt_nextOpening hb hwbP
  have hbprod : b*(Q-P)<1/4 := by rw [hQ]; exact (opening_gap hb hwbP).2
  have hgap : Q-P<1/76 := gap_time hb hbprod (by linarith only [hb19])
  have hyt : y*(Q-P)<(1/3)*(1/4) :=
    ratio_travel_le hPQ (show y≤(1/3)*b by linarith only [hyb3]) (by norm_num) hbprod
  have hpos : 0<y*(Q-P) := mul_pos hy (sub_pos.mpr hPQ)
  have hyQ : ¬InWay y Q := clear_after_phase hy hPQ hyP (by linarith only [hyt])
  have hbQ : ¬InWay b Q := by rw [hQ]; exact not_inWay_at_nextOpening hb
  have hmQ : IsMove ds P Q := by rw [hQ]; exact hmP
  exact ⟨Q,hQ,hmQ,hPQ,hgap,hbprod,by linarith only [hyt],
    by linarith only [hyP,hpos], by linarith only [hyP,hyt],hbQ,hyQ⟩

/-- Any actual selector r at P with y < 3r keeps y (at its own phase
n + 1/8 at P) clear at r's opening. -/
theorem retained_by_selector {r y P : ℝ} {n : ℤ} (hr : 0<r) (hy : 0<y)
    (hyr : y<3*r) (hyP : y*P=(n:ℝ)+1/8) (hwr : InWay r P) :
    ¬InWay y (nextOpening r P) := by
  have hPQ : P<nextOpening r P := lt_nextOpening hr hwr
  have hrprod := (opening_gap hr hwr).2
  have ht := ratio_travel hPQ hyr (by norm_num) hrprod
  exact clear_after_phase hy hPQ hyP (by linarith only [ht])

/-- The b-selected continuation of the mid sub-face, as its own declaration. -/
private theorem low_mid_Q {ds : Finset ℝ} {b c f x y J L M P : ℝ}
    {NC NF NX ny : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hb19 : 19<b)
    (hcb : 3*c<b) (hcy : c≤y) (hyb3 : 3*y≤b) (hfc3 : 3*f<c) (hxb : 3*x<b)
    (hMP : M<P) (hLP : L<P) (hJP : J<P) (hPlo : 1/8<P) (hPhi : P<595/684)
    (hcMphase : c*M=(NC:ℝ)+1/8) (hfLphase : f*L=(NF:ℝ)+1/8)
    (hxJphase : x*J=(NX:ℝ)+1/8) (hyPphase : y*P=(ny:ℝ)+1/8)
    (hcPM : c*(P-M)<1/3) (hfPL : f*(P-L)<1/12+1/28+1/12)
    (hxPJ : x*(P-J)<43/180+1/12+7/180)
    (hwbP : InWay b P) (hmP : IsMove ds P (nextOpening b P)) :
    ∃ Q : ℝ, Q=nextOpening b P ∧ InWay b P ∧ IsMove ds P Q ∧
      1/8<Q ∧ Q<151/171 ∧
      ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧
        r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧ (r=1 → 7/8<Q)) := by
  obtain ⟨Q,hQ,hmQ,hPQ,hgap,hbprod,_hyt,_hylo,_hyhi,hbQ,hyQ⟩ :=
    low_b_step_retains_y hb hy hb19 hyb3 hyPphase hwbP hmP
  have hcQP : c*(Q-P)<(1/3)*(1/4) :=
    ratio_travel_le hPQ (show c≤(1/3)*b by linarith only [hcy,hyb3]) (by norm_num) hbprod
  have hfQP : f*(Q-P)<(1/9)*(1/4) :=
    ratio_travel hPQ (show f<(1/9)*b by linarith only [hfc3,hcb]) (by norm_num) hbprod
  have hxQP : x*(Q-P)<(1/3)*(1/4) :=
    ratio_travel hPQ (show x<(1/3)*b by linarith only [hxb]) (by norm_num) hbprod
  have hcQ : ¬InWay c Q :=
    clear_after_phase hc (hMP.trans hPQ) hcMphase (by linarith only [hcQP,hcPM])
  have hfQ : ¬InWay f Q :=
    clear_after_phase hf (hLP.trans hPQ) hfLphase (by linarith only [hfQP,hfPL])
  have hxQ : ¬InWay x Q :=
    clear_after_phase hx (hJP.trans hPQ) hxJphase (by linarith only [hxQP,hxPJ])
  have hQlo : 1/8<Q := by linarith only [hPlo,hPQ]
  have hQhi : Q<151/171 := by linarith only [hPhi,hgap]
  refine ⟨Q,hQ,hwbP,hmQ,hQlo,hQhi,hbQ,hcQ,hfQ,hxQ,hyQ,?_⟩
  rcases step_or_lonely ds Q with hl | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl hl
  · have hrb : r≠b := by intro he; subst r; exact hbQ hwr
    have hrc : r≠c := by intro he; subst r; exact hcQ hwr
    have hrf : r≠f := by intro he; subst r; exact hfQ hwr
    have hrx : r≠x := by intro he; subst r; exact hxQ hwr
    have hry : r≠y := by intro he; subst r; exact hyQ hwr
    have hr1 : r=1 → 7/8<Q := by
      intro he
      by_contra hle
      rw [he] at hwr
      exact one_clear_le hQlo.le (le_of_not_gt hle) hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hrb,hrc,hrf,hrx,hry,hr1⟩

/-- Mid sub-face c ≤ y, 3y ≤ b: P clears c, f, x, y and the anchor; P is
lonely, or selects an actual reader outside {1,b,c,f,x,y}, or selects b and
the b opening Q clears b, c, f, x, y. -/
theorem fresh_low_mid_facet
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hcy : c≤y) (hyb3 : 3*y≤b) :
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧ P<595/684 ∧
      ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧ ¬InWay 1 P ∧
      (Fresh.Cascade.LonelyAt ds P ∨
       (∃ r∈ds, InWay r P ∧ IsMove ds P (nextOpening r P) ∧
          r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y) ∨
       (∃ Q : ℝ, Q=nextOpening b P ∧ InWay b P ∧ IsMove ds P Q ∧
          1/8<Q ∧ Q<151/171 ∧
          ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
          (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
            IsMove ds Q (nextOpening r Q) ∧
            r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧ (r=1 → 7/8<Q)))) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hx : 0<x := by linarith only [hxlower]
  obtain ⟨hfc3,hJL,hLM,hMN,hNlo,hNbound,hcNM,hfNL,hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  have hy45 : (45:ℝ)/7<y := by linarith only [hcy,hfc3,hxf,hxlower]
  have hy : 0<y := by linarith only [hy45]
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P=nextOpening y N := ⟨_,rfl⟩
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyprod : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  have hPgap : P-N<7/180 := gap_time hy hyprod (by linarith only [hy45])
  have hPhi : P<595/684 := by linarith only [hNbound,hPgap]
  have hPlo : 1/8<P := by linarith only [hNlo,hNP]
  obtain ⟨NX,hNX⟩ := own_phase hx hwxH
  have hxJphase : x*J=(NX:ℝ)+1/8 := by rw [hJ]; exact hNX
  obtain ⟨NF,hNF⟩ := own_phase hf hfK
  have hfLphase : f*L=(NF:ℝ)+1/8 := by rw [hL]; exact hNF
  obtain ⟨NC,hNC⟩ := own_phase hc hwcL
  have hcMphase : c*M=(NC:ℝ)+1/8 := by rw [hM]; exact hNC
  obtain ⟨ny,hny⟩ := own_phase hy hwyN
  have hyPphase : y*P=(ny:ℝ)+1/8 := by rw [hP]; exact hny
  have hcPN : c*(P-N)<1*(1/4) :=
    ratio_travel_le hNP (show c≤1*y by linarith only [hcy]) (by norm_num) hyprod
  have hfPN : f*(P-N)<(1/3)*(1/4) :=
    ratio_travel hNP (show f<(1/3)*y by linarith only [hfc3,hcy]) (by norm_num) hyprod
  have hxPN : x*(P-N)<(7/45)*(1/4) :=
    ratio_travel hNP (show x<(7/45)*y by linarith only [hxf,hfc3,hcy]) (by norm_num) hyprod
  have hMP : M<P := hMN.trans hNP
  have hLP : L<P := hLM.trans hMP
  have hJP : J<P := hJL.trans hLP
  have hcPM : c*(P-M)<1/3 := by linarith only [hcPN,hcNM]
  have hfPL : f*(P-L)<1/12+1/28+1/12 := by linarith only [hfPN,hfNL]
  have hxPJ : x*(P-J)<43/180+1/12+7/180 := by linarith only [hxPN,hxNJ]
  have hcP : ¬InWay c P := clear_after_phase hc hMP hcMphase (by linarith only [hcPM])
  have hfP : ¬InWay f P := clear_after_phase hf hLP hfLphase (by linarith only [hfPL])
  have hxP : ¬InWay x P := clear_after_phase hx hJP hxJphase (by linarith only [hxPJ])
  have hyP : ¬InWay y P := by rw [hP]; exact not_inWay_at_nextOpening hy
  have h1P : ¬InWay 1 P := one_clear_le hPlo.le (by linarith only [hPhi])
  have hmNP : IsMove ds N P := by rw [hP]; exact hmN
  refine ⟨P,hP,hmNP,hPlo,hPhi,hcP,hfP,hxP,hyP,h1P,?_⟩
  rcases step_or_lonely ds P with hl | ⟨r,hr,hwr,hmr⟩
  · exact Or.inl hl
  · have hr1 : r≠1 := by intro he; subst r; exact h1P hwr
    have hrc : r≠c := by intro he; subst r; exact hcP hwr
    have hrf : r≠f := by intro he; subst r; exact hfP hwr
    have hrx : r≠x := by intro he; subst r; exact hxP hwr
    have hry : r≠y := by intro he; subst r; exact hyP hwr
    by_cases hrb : r=b
    · rw [hrb] at hwr hmr
      right; right
      exact low_mid_Q hb hc hf hx hy hb19 hcb hcy hyb3 hfc3 hxb
        hMP hLP hJP hPlo hPhi hcMphase hfLphase hxJphase hyPphase
        hcPM hfPL hxPJ hwr hmr
    · exact Or.inr (Or.inl ⟨r,hr,hwr,hmr,hr1,hrb,hrc,hrf,hrx,hry⟩)

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms ratio_travel_le
#print axioms gap_time
#print axioms clear_after_phase
#print axioms recapture_window
#print axioms threshold_reader
#print axioms one_clear_le
#print axioms step_or_lonely
#print axioms entry_shape
#print axioms chain_bounds
#print axioms fresh_low_P_state
#print axioms fresh_y_recapture_thresholds
#print axioms fresh_y_wide_P
#print axioms low_b_step_retains_y
#print axioms retained_by_selector
#print axioms low_mid_Q
#print axioms fresh_low_mid_facet

end N8Review.ClaudeTailFreshYLowDec4CoreV2
