import ClaudeTailFreshYRecaptureDec4CoreV2

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-FRESH-F-AFTER-C-RECAPTURE). NOT compiled here; root is the sole serial
compiler. Reuses the public laws of the root-fixed
`ClaudeTailFreshYRecaptureDec4CoreV2` (`retained_under_max`,
`selected_step_dichotomy`, `fresh_entry_strip`, `c_recapture_selected_step`).

Word: K -f-> L, M = nextOpening c L, N = nextOpening b M, y active at N,
P = nextOpening y N; c in way at P and actually selected, R = nextOpening c P;
f CLEAR at P, in way at R and actually selected, S = nextOpening f R.

* `fresh_f_after_c_recapture`: derived from the actual history: f's window
  label at R exceeds its own-opening label at L (n_f + 1 ≤ k_f), so
  3/4 < f(R-L), and this forces 46y < 21f; f's exact entry strip
  k_f - 1/8 - 1/12 < fP ≤ k_f - 1/8, k_f - 1/8 < fR < k_f - 1/24, hence
  1/6 < f(S-R) < 1/4; c (own phase m_c + 1/8 at R, c > 3f) travels more than
  1/2 during f's step and is in way at S only after more than 3/4; f and y
  clear at S; x and the anchor, if active at R, clear at S; S is lonely or the
  actual selector r ∉ {f,y} has (r in way at R -> 3f ≤ r).
* `fresh_f_then_c_step`: c actually selected at S keeps c, f, y clear at
  T = nextOpening c S and the selector rule continues.
-/

namespace N8Review.ClaudeTailFreshFAfterCDec4CoreV1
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

/-- Integer label step. -/
private theorem int_step {a b : ℤ} (h : (a:ℝ) < (b:ℝ)) : (a:ℝ)+1 ≤ (b:ℝ) := by
  have h2 : a < b := by exact_mod_cast h
  have h3 : a + 1 ≤ b := by omega
  exact_mod_cast h3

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

/-- f clear at P, fresh in way at R = nextOpening c P (c recaptured and
selected at P), f actually selected at R: the derived data at
S = nextOpening f R. -/
theorem fresh_f_after_c_recapture
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N P R : ℝ}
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
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P))
    (hR : R=nextOpening c P)
    (hfP : ¬InWay f P) (hwfR : InWay f R) (hmR : IsMove ds R (nextOpening f R)) :
    ∃ S : ℝ, ∃ nf kf ny mc : ℤ,
      S=nextOpening f R ∧ IsMove ds P R ∧ IsMove ds R S ∧
      1/8<P ∧ P<R ∧ R<S ∧ S-R<7/60 ∧
      (45:ℝ)/7<c ∧ 8*y<3*c ∧ 46*y<21*f ∧
      f*L=(nf:ℝ)+1/8 ∧ f*S=(kf:ℝ)+1/8 ∧ (nf:ℝ)+1≤(kf:ℝ) ∧ 3/4<f*(R-L) ∧
      (kf:ℝ)-1/8-1/12<f*P ∧ f*P≤(kf:ℝ)-1/8 ∧
      (kf:ℝ)-1/8<f*R ∧ f*R<(kf:ℝ)-1/24 ∧
      1/6<f*(S-R) ∧ f*(S-R)<1/4 ∧
      c*R=(mc:ℝ)+1/8 ∧ 1/2<c*(S-R) ∧ (InWay c S → 3/4<c*(S-R)) ∧
      y*P=(ny:ℝ)+1/8 ∧ y*(S-P)<3/32+21/184 ∧
      ¬InWay f S ∧ ¬InWay y S ∧
      (InWay x R → ¬InWay x S) ∧ ((1:ℝ)∈ds → InWay 1 R → ¬InWay 1 S) ∧
      (Fresh.Cascade.LonelyAt ds S ∨ ∃ r∈ds, InWay r S ∧
        IsMove ds S (nextOpening r S) ∧ r≠f ∧ r≠y ∧ (InWay r R → 3*f≤r)) := by
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hxlower := hmin x hxmem
  have hx : 0<x := by linarith only [hxlower]
  have hy : 0<y := by linarith only [hmin y hymem]
  obtain ⟨hfc3,_hJL,hLM,hMN,_hNlo,_hNbound,_hcNM,hfNL,_hxNJ⟩ :=
    chain_bounds hb hc hf hxlower hcmem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
  obtain ⟨R',_nc,mc,hR',hmPR,hPR,_hRgap,hPlo,_hRhi,_hcM,hcR,_hadv,_hrec,hcy8,hyRP,
      _hcRc,_hyR,_hfret,_hxret,_h1P,_hfstrip,_hxstrip,_h1fresh,_hres⟩ :=
    N8Review.ClaudeTailFreshYRecaptureDec4CoreV2.c_recapture_selected_step hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hxf hxb hHlo hHhi hwxH hJ hwBJ hK
      hcK hfK hmK hL hwcL hM hwbM hN hwyN hP hwcP hmP
  have hRR : R'=R := hR'.trans hR.symm
  rw [hRR] at hmPR hPR hcR hyRP
  have hcLower : (45:ℝ)/7<c := by linarith only [hfc3,hxf,hxlower]
  have hfLower : (15:ℝ)/7<f := by linarith only [hxf,hxlower]
  have hNP : N<P := by rw [hP]; exact lt_nextOpening hy hwyN
  have hyprod : y*(P-N)<1/4 := by rw [hP]; exact (opening_gap hy hwyN).2
  have hcprod : c*(R-P)<1/4 := by rw [hR]; exact (opening_gap hc hwcP).2
  have hfRP : f*(R-P)<(1/3)*(1/4) :=
    ratio_travel hPR (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcprod
  obtain ⟨nf,hnf⟩ := own_phase hf hfK
  have hfLphase : f*L=(nf:ℝ)+1/8 := by rw [hL]; exact hnf
  obtain ⟨kf,hfS0,hstlo,hsthi⟩ := fresh_entry_strip hf hPR hfP hwfR
    (show f*(R-P)<1/12 by linarith only [hfRP])
  obtain ⟨S,hS⟩ : ∃ S : ℝ, S=nextOpening f R := ⟨_,rfl⟩
  have hfSphase : f*S=(kf:ℝ)+1/8 := by rw [hS]; exact hfS0
  have hRS : R<S := by rw [hS]; exact lt_nextOpening hf hwfR
  have hfprodS : f*(S-R)<1/4 := by rw [hS]; exact (opening_gap hf hwfR).2
  have hLP : L<P := hLM.trans (hMN.trans hNP)
  have hfPL : 0<f*(P-L) := mul_pos hf (sub_pos.mpr hLP)
  have hadvf : (nf:ℝ)+1≤(kf:ℝ) := int_step (by linarith only [hfLphase,hfPL,hsthi])
  have hfRlo : (kf:ℝ)-1/8<f*R := by linarith only [hfSphase,hfprodS]
  have hfRhi : f*R<(kf:ℝ)-1/24 := by linarith only [hsthi,hfRP]
  have hrecf : 3/4<f*(R-L) := by linarith only [hfRlo,hadvf,hfLphase]
  have hfSRlo : 1/6<f*(S-R) := by linarith only [hfSphase,hfRhi]
  have hSgap : S-R<7/60 := gap_time hf hfprodS (by linarith only [hfLower])
  have h46 : 46*y<21*f := by
    by_contra hcon
    have hle : f≤(46/21)*y := by linarith only [le_of_not_gt hcon]
    have ht := ratio_travel_le hNP hle (by norm_num) hyprod
    linarith only [ht,hrecf,hfNL,hfRP]
  have h3f : (3*f)*(S-R)<c*(S-R) := mul_lt_mul_of_pos_right hfc3 (sub_pos.mpr hRS)
  have hcSR : 1/2<c*(S-R) := by linarith only [h3f,hfSRlo]
  have hcrec : InWay c S → 3/4<c*(S-R) := fun hw => recapture_window hc hRS hcR hw
  obtain ⟨ny,hny⟩ := own_phase hy hwyN
  have hyPphase : y*P=(ny:ℝ)+1/8 := by rw [hP]; exact hny
  have hySR : y*(S-R)<(21/46)*(1/4) :=
    ratio_travel hRS (show y<(21/46)*f by linarith only [h46]) (by norm_num) hfprodS
  have hySP : y*(S-P)<3/32+21/184 := by linarith only [hyRP,hySR]
  have hySc : ¬InWay y S :=
    clear_after_phase hy (hPR.trans hRS) hyPphase (by linarith only [hySP])
  have hfSc : ¬InWay f S := by rw [hS]; exact not_inWay_at_nextOpening hf
  have hxret : InWay x R → ¬InWay x S := fun hw => by
    rw [hS]
    exact retained_under_max hf hx hxmem hwfR hw hmR (by linarith only [hxf,hf])
  have h1ret : (1:ℝ)∈ds → InWay 1 R → ¬InWay 1 S := fun h1 hw => by
    rw [hS]
    exact retained_under_max hf one_pos h1 hwfR hw hmR (by linarith only [hfLower])
  have hmRS : IsMove ds R S := by rw [hS]; exact hmR
  have hdich := selected_step_dichotomy hmin hf hwfR hmR
  rw [← hS] at hdich
  have hres : Fresh.Cascade.LonelyAt ds S ∨ ∃ r∈ds, InWay r S ∧
      IsMove ds S (nextOpening r S) ∧ r≠f ∧ r≠y ∧ (InWay r R → 3*f≤r) := by
    rcases hdich with hl | ⟨r,hr,hwr,hmr,hrf,hrR⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrf,?_,hrR⟩
      intro he
      subst r
      exact hySc hwr
  exact ⟨S,nf,kf,ny,mc,hS,hmPR,hmRS,hPlo,hPR,hRS,hSgap,hcLower,hcy8,h46,
    hfLphase,hfSphase,hadvf,hrecf,hstlo,hsthi,hfRlo,hfRhi,hfSRlo,hfprodS,
    hcR,hcSR,hcrec,hyPphase,hySP,hfSc,hySc,hxret,h1ret,hres⟩

/-- c actually selected at S (after the fresh f step): its opening T keeps c,
f (own phase at S) and y (own phase at P) clear; the selector rule
continues at T. -/
theorem fresh_f_then_c_step {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {c f y P S : ℝ} {ny kf : ℤ}
    (hc : 0<c) (hf : 0<f) (hy : 0<y) (hfc3 : 3*f<c) (hcLower : (45:ℝ)/7<c)
    (hcy8 : 8*y<3*c) (hPS : P<S) (hyPphase : y*P=(ny:ℝ)+1/8)
    (hySP : y*(S-P)<3/32+21/184) (hfSphase : f*S=(kf:ℝ)+1/8)
    (hwcS : InWay c S) (hmS : IsMove ds S (nextOpening c S)) :
    ∃ T : ℝ, T=nextOpening c S ∧ IsMove ds S T ∧ S<T ∧ T-S<7/180 ∧
      ¬InWay c T ∧ ¬InWay f T ∧ ¬InWay y T ∧
      (Fresh.Cascade.LonelyAt ds T ∨ ∃ r∈ds, InWay r T ∧
        IsMove ds T (nextOpening r T) ∧ r≠c ∧ r≠f ∧ r≠y ∧ (InWay r S → 3*c≤r)) := by
  obtain ⟨T,hT⟩ : ∃ T : ℝ, T=nextOpening c S := ⟨_,rfl⟩
  have hST : S<T := by rw [hT]; exact lt_nextOpening hc hwcS
  have hcprod : c*(T-S)<1/4 := by rw [hT]; exact (opening_gap hc hwcS).2
  have hgap : T-S<7/180 := gap_time hc hcprod (by linarith only [hcLower])
  have hfTS : f*(T-S)<(1/3)*(1/4) :=
    ratio_travel hST (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcprod
  have hyTS : y*(T-S)<(3/8)*(1/4) :=
    ratio_travel hST (show y<(3/8)*c by linarith only [hcy8]) (by norm_num) hcprod
  have hfT : ¬InWay f T := clear_after_phase hf hST hfSphase (by linarith only [hfTS])
  have hyT : ¬InWay y T :=
    clear_after_phase hy (hPS.trans hST) hyPphase (by linarith only [hySP,hyTS])
  have hcT : ¬InWay c T := by rw [hT]; exact not_inWay_at_nextOpening hc
  have hmT : IsMove ds S T := by rw [hT]; exact hmS
  have hdich := selected_step_dichotomy hmin hc hwcS hmS
  rw [← hT] at hdich
  refine ⟨T,hT,hmT,hST,hgap,hcT,hfT,hyT,?_⟩
  rcases hdich with hl | ⟨r,hr,hwr,hmr,hrc,hrS⟩
  · exact Or.inl hl
  · have hrf : r≠f := by intro he; subst r; exact hfT hwr
    have hry : r≠y := by intro he; subst r; exact hyT hwr
    exact Or.inr ⟨r,hr,hwr,hmr,hrc,hrf,hry,hrS⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms ratio_travel_le
#print axioms gap_time
#print axioms clear_after_phase
#print axioms recapture_window
#print axioms int_step
#print axioms chain_bounds
#print axioms fresh_f_after_c_recapture
#print axioms fresh_f_then_c_step

end N8Review.ClaudeTailFreshFAfterCDec4CoreV1
