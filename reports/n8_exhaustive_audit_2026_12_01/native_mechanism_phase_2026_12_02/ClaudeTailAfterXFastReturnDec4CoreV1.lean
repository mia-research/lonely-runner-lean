import ClaudeTailNativeRecaptureMapDec4CoreV1

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 1, task
RW1-AFTER-X-FAST-RETURN). NOT compiled here; root is the sole serial compiler.
Depends on the frozen, not yet checked `ClaudeTailNativeRecaptureMapDec4CoreV1`
(public `actual_word_fresh_x`, `slow_entry_after_fast_step`) and on the checked
`ClaudeTailFreshYRecaptureDec4CoreV2` (`retained_under_max`,
`selected_step_dichotomy`).

Actual word K -f-> L -c-> M -b-> N -y-> P -c-> R -f-> S -c-> T -x-> V -f-> W.
Every transition is an explicit `IsMove` input and is returned.

* `f_clear_at_T`: f's own phase at S and 3f < c force f clear at T. The paid
  return law for a reader already active at T therefore has no instance here.
* `old_reader_return_in_slow_step`: the native recapture of an old reader
  during a slow reader's step (same constants as c at P in RecaptureCoreV2:
  1/12 before the step, threshold 8/3). Instance (f, x, S, T, V): label advance
  m_f >= k_f + 1, 3/4 < f(V - S), 8x < 3f.
* `selected_step_retains2/3`, `retained_with_budget`: one selected step of a
  fast reader keeps every named slower reader clear from its own phase and
  named cumulative travel.
* `actual_word_f_return_at_V`: f in way at V (branch premise, kept
  conditional) and actually selected V -> W retains x and y.
* Continuations at W through actual b/c selections: `c_selected_at_W`,
  `b_after_c_step`, `b_selected_at_W`, `c_fresh_at_b_opening`, and the chains
  `chain_c_then_b`, `chain_b_then_c`, `b_return_after_b_then_c`.
-/

namespace N8Review.ClaudeTailAfterXFastReturnDec4CoreV1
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

private theorem clear_after_phase {s A B : ℝ} {N : ℤ} (hs : 0<s) (hAB : A<B)
    (hA : s*A=(N:ℝ)+1/8) (hgap : s*(B-A)<3/4) : ¬InWay s B := by
  have hpos : 0<s*(B-A) := mul_pos hs (sub_pos.mpr hAB)
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · linarith only [hA,hpos]
  · linarith only [hA,hgap]

/-- Local copy of the private helper of the same name in RecaptureCoreV2. -/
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

/-- Source distinction: f's own phase at S (S = nextOpening f R) and 3f < c
force f clear at T = nextOpening c S. -/
theorem f_clear_at_T {c f R S T : ℝ} (hc : 0<c) (hf : 0<f) (hfc3 : 3*f<c)
    (hwfR : InWay f R) (hS : S=nextOpening f R)
    (hwcS : InWay c S) (hT : T=nextOpening c S) :
    ∃ kf : ℤ, f*S=(kf:ℝ)+1/8 ∧ S<T ∧ c*(T-S)<1/4 ∧ f*(T-S)<1/12 ∧
      ¬InWay f T := by
  obtain ⟨kf,hkf⟩ := own_phase hf hwfR
  have hfS : f*S=(kf:ℝ)+1/8 := by rw [hS]; exact hkf
  have hST : S<T := by rw [hT]; exact lt_nextOpening hc hwcS
  have hcTS : c*(T-S)<1/4 := by rw [hT]; exact (opening_gap hc hwcS).2
  have hfTS : f*(T-S)<(1/3)*(1/4) :=
    ratio_travel hST (show f<(1/3)*c by linarith only [hfc3]) (by norm_num) hcTS
  exact ⟨kf,hfS,hST,hcTS,by linarith only [hfTS],
    clear_after_phase hf hST hfS (by linarith only [hfTS])⟩

/-- The native recapture of an old reader s (own phase at A, travel below 1/12
up to B) during a slow reader q's step B -> C. Instances: (c,y,M,N,P) in
RecaptureCoreV2 and (f,x,S,T,V) here. -/
theorem old_reader_return_in_slow_step {s q A B C : ℝ} {k : ℤ}
    (hs : 0<s) (hq : 0<q) (hAB : A<B) (hBC : B<C)
    (hA : s*A=(k:ℝ)+1/8) (hsAB : s*(B-A)<1/12) (hqBC : q*(C-B)<1/4)
    (hwC : InWay s C) :
    ∃ m : ℤ, (k:ℝ)+1≤(m:ℝ) ∧ s*nextOpening s C=(m:ℝ)+1/8 ∧
      3/4<s*(C-A) ∧ 2/3<s*(C-B) ∧ 8*q<3*s ∧
      C<nextOpening s C ∧ s*(nextOpening s C-C)<1/4 := by
  have hAC : A<C := hAB.trans hBC
  have hrec := recapture_window hs hAC hA hwC
  have hCB : 2/3<s*(C-B) := by linarith only [hrec,hsAB]
  have h83 : 8*q<3*s := by
    by_contra hcon
    have hle : s≤(8/3)*q := by linarith only [le_of_not_gt hcon]
    have ht := ratio_travel_le hBC hle (by norm_num) hqBC
    linarith only [ht,hCB]
  obtain ⟨m,hm⟩ := exists_near_int hwC
  have habs := abs_lt.mp hm
  have hW : s*nextOpening s C=(m:ℝ)+1/8 := by
    rw [nextOpening_eq hm]
    field_simp
  have hadv : (k:ℝ)+1≤(m:ℝ) := int_step (by linarith only [hA,hrec,habs.2])
  exact ⟨m,hadv,hW,hrec,hCB,h83,lt_nextOpening hs hwC,(opening_gap hs hwC).2⟩

/-- A slower reader with own phase at A0 and named cumulative travel g up to
A stays clear through a step A -> B of a reader q with q(B - A) < 1/4. -/
theorem retained_with_budget {s q A0 A B ρ g : ℝ} {k : ℤ} (hs : 0<s) (hρ : 0<ρ)
    (hsq : s≤ρ*q) (h0 : A0≤A) (hAB : A<B) (hph : s*A0=(k:ℝ)+1/8)
    (hcum : s*(A-A0)≤g) (hqprod : q*(B-A)<1/4) (hsum : g+ρ*(1/4)≤3/4) :
    s*(B-A0)<g+ρ*(1/4) ∧ ¬InWay s B := by
  have ht := ratio_travel_le hAB hsq hρ hqprod
  have htot : s*(B-A0)<g+ρ*(1/4) := by linarith only [ht,hcum]
  exact ⟨htot,clear_after_phase hs (lt_of_le_of_lt h0 hAB) hph
    (by linarith only [htot,hsum])⟩

/-- One actual selected step A -> B = nextOpening q A with two named slower
readers. -/
theorem selected_step_retains2 {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {q A B s1 s2 A1 A2 ρ1 ρ2 g1 g2 : ℝ} {k1 k2 : ℤ}
    (hq : 0<q) (hs1 : 0<s1) (hs2 : 0<s2) (hρ1 : 0<ρ1) (hρ2 : 0<ρ2)
    (hsq1 : s1≤ρ1*q) (hsq2 : s2≤ρ2*q) (h01 : A1≤A) (h02 : A2≤A)
    (hph1 : s1*A1=(k1:ℝ)+1/8) (hph2 : s2*A2=(k2:ℝ)+1/8)
    (hcum1 : s1*(A-A1)≤g1) (hcum2 : s2*(A-A2)≤g2)
    (hsum1 : g1+ρ1*(1/4)≤3/4) (hsum2 : g2+ρ2*(1/4)≤3/4)
    (hwq : InWay q A) (hB : B=nextOpening q A) (hm : IsMove ds A B) :
    A<B ∧ q*(B-A)<1/4 ∧ s1*(B-A1)<g1+ρ1*(1/4) ∧ s2*(B-A2)<g2+ρ2*(1/4) ∧
      ¬InWay q B ∧ ¬InWay s1 B ∧ ¬InWay s2 B ∧
      (∀ s∈ds, InWay s A → s<3*q → ¬InWay s B) ∧
      (Fresh.Cascade.LonelyAt ds B ∨ ∃ r∈ds, InWay r B ∧
        IsMove ds B (nextOpening r B) ∧ r≠q ∧ r≠s1 ∧ r≠s2 ∧
        (InWay r A → 3*q≤r)) := by
  have hAB : A<B := by rw [hB]; exact lt_nextOpening hq hwq
  have hqprod : q*(B-A)<1/4 := by rw [hB]; exact (opening_gap hq hwq).2
  obtain ⟨ht1,hc1⟩ := retained_with_budget hs1 hρ1 hsq1 h01 hAB hph1 hcum1 hqprod hsum1
  obtain ⟨ht2,hc2⟩ := retained_with_budget hs2 hρ2 hsq2 h02 hAB hph2 hcum2 hqprod hsum2
  have hqc : ¬InWay q B := by rw [hB]; exact not_inWay_at_nextOpening hq
  have hm' : IsMove ds A (nextOpening q A) := by rw [← hB]; exact hm
  have hslow : ∀ s∈ds, InWay s A → s<3*q → ¬InWay s B := by
    intro s hs hws hsq
    have hspos : 0<s := by linarith only [hmin s hs]
    have h := retained_under_max hq hspos hs hwq hws hm' hsq
    rw [← hB] at h
    exact h
  have hd := selected_step_dichotomy hmin hq hwq hm'
  rw [← hB] at hd
  have hres : Fresh.Cascade.LonelyAt ds B ∨ ∃ r∈ds, InWay r B ∧
      IsMove ds B (nextOpening r B) ∧ r≠q ∧ r≠s1 ∧ r≠s2 ∧
      (InWay r A → 3*q≤r) := by
    rcases hd with hl | ⟨r,hr,hwr,hmr,hrq,hrA⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrq,?_,?_,hrA⟩
      · intro he
        subst r
        exact hc1 hwr
      · intro he
        subst r
        exact hc2 hwr
  exact ⟨hAB,hqprod,ht1,ht2,hqc,hc1,hc2,hslow,hres⟩

/-- The same with three named slower readers. -/
theorem selected_step_retains3 {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {q A B s1 s2 s3 A1 A2 A3 ρ1 ρ2 ρ3 g1 g2 g3 : ℝ} {k1 k2 k3 : ℤ}
    (hq : 0<q) (hs1 : 0<s1) (hs2 : 0<s2) (hs3 : 0<s3)
    (hρ1 : 0<ρ1) (hρ2 : 0<ρ2) (hρ3 : 0<ρ3)
    (hsq1 : s1≤ρ1*q) (hsq2 : s2≤ρ2*q) (hsq3 : s3≤ρ3*q)
    (h01 : A1≤A) (h02 : A2≤A) (h03 : A3≤A)
    (hph1 : s1*A1=(k1:ℝ)+1/8) (hph2 : s2*A2=(k2:ℝ)+1/8) (hph3 : s3*A3=(k3:ℝ)+1/8)
    (hcum1 : s1*(A-A1)≤g1) (hcum2 : s2*(A-A2)≤g2) (hcum3 : s3*(A-A3)≤g3)
    (hsum1 : g1+ρ1*(1/4)≤3/4) (hsum2 : g2+ρ2*(1/4)≤3/4) (hsum3 : g3+ρ3*(1/4)≤3/4)
    (hwq : InWay q A) (hB : B=nextOpening q A) (hm : IsMove ds A B) :
    A<B ∧ q*(B-A)<1/4 ∧ s1*(B-A1)<g1+ρ1*(1/4) ∧ s2*(B-A2)<g2+ρ2*(1/4) ∧
      s3*(B-A3)<g3+ρ3*(1/4) ∧
      ¬InWay q B ∧ ¬InWay s1 B ∧ ¬InWay s2 B ∧ ¬InWay s3 B ∧
      (∀ s∈ds, InWay s A → s<3*q → ¬InWay s B) ∧
      (Fresh.Cascade.LonelyAt ds B ∨ ∃ r∈ds, InWay r B ∧
        IsMove ds B (nextOpening r B) ∧ r≠q ∧ r≠s1 ∧ r≠s2 ∧ r≠s3 ∧
        (InWay r A → 3*q≤r)) := by
  obtain ⟨hAB,hqprod,ht1,ht2,hqc,hc1,hc2,hslow,hd⟩ :=
    selected_step_retains2 hmin hq hs1 hs2 hρ1 hρ2 hsq1 hsq2 h01 h02 hph1 hph2
      hcum1 hcum2 hsum1 hsum2 hwq hB hm
  obtain ⟨ht3,hc3⟩ := retained_with_budget hs3 hρ3 hsq3 h03 hAB hph3 hcum3 hqprod hsum3
  have hres : Fresh.Cascade.LonelyAt ds B ∨ ∃ r∈ds, InWay r B ∧
      IsMove ds B (nextOpening r B) ∧ r≠q ∧ r≠s1 ∧ r≠s2 ∧ r≠s3 ∧
      (InWay r A → 3*q≤r) := by
    rcases hd with hl | ⟨r,hr,hwr,hmr,hrq,hr1,hr2,hrA⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrq,hr1,hr2,?_,hrA⟩
      intro he
      subst r
      exact hc3 hwr
  exact ⟨hAB,hqprod,ht1,ht2,ht3,hqc,hc1,hc2,hc3,hslow,hres⟩

/-- The actual word through V -> W with f in way at V (branch premise) and
actually selected. All transitions are explicit `IsMove` inputs, returned. -/
theorem actual_word_f_return_at_V
    {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K L M N P R S T V W : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hxf : 15*x<7*f) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hmLM : IsMove ds L M)
    (hwbM : InWay b M) (hN : N=nextOpening b M) (hmMN : IsMove ds M N)
    (hwyN : InWay y N) (hP : P=nextOpening y N) (hmNP : IsMove ds N P)
    (hwcP : InWay c P) (hR : R=nextOpening c P) (hmPR : IsMove ds P R)
    (hwfR : InWay f R) (hS : S=nextOpening f R) (hmRS : IsMove ds R S)
    (hwcS : InWay c S) (hT : T=nextOpening c S) (hmST : IsMove ds S T)
    (hxS : ¬InWay x S) (hxT : InWay x T)
    (hV : V=nextOpening x T) (hmTV : IsMove ds T V)
    (hwfV : InWay f V) (hW : W=nextOpening f V) (hmVW : IsMove ds V W) :
    (IsMove ds K L ∧ IsMove ds L M ∧ IsMove ds M N ∧ IsMove ds N P ∧
      IsMove ds P R ∧ IsMove ds R S ∧ IsMove ds S T ∧ IsMove ds T V ∧
      IsMove ds V W) ∧
    ∃ kf mf k ny : ℤ, 3*f<c ∧ 14*y<15*x ∧ 1/8<W ∧ P<V ∧ V<W ∧
      f*S=(kf:ℝ)+1/8 ∧ f*(T-S)<1/12 ∧ ¬InWay f T ∧
      (kf:ℝ)+1≤(mf:ℝ) ∧ 3/4<f*(V-S) ∧ 2/3<f*(V-T) ∧ 8*x<3*f ∧
      f*W=(mf:ℝ)+1/8 ∧ f*(W-V)<1/4 ∧
      x*V=(k:ℝ)+1/8 ∧ y*P=(ny:ℝ)+1/8 ∧ x*(W-V)<7/60 ∧ y*(W-P)<101/168 ∧
      ¬InWay f W ∧ ¬InWay x W ∧ ¬InWay y W ∧
      ((1:ℝ)∈ds → InWay 1 V → ¬InWay 1 W) ∧
      (∀ s∈ds, InWay s V → s<3*f → ¬InWay s W) ∧
      (Fresh.Cascade.LonelyAt ds W ∨ ∃ r∈ds, InWay r W ∧
        IsMove ds W (nextOpening r W) ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r V → 3*f≤r)) := by
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hx1 := hmin x hxmem
  have hx : 0<x := by linarith only [hx1]
  have hy : 0<y := by linarith only [hmin y hymem]
  have hmKL : IsMove ds K L := by rw [hL]; exact hmK
  have hwcL0 : InWay c (nextOpening f K) := by rw [← hL]; exact hwcL
  have hfc3 : 3*f<c := (returned_second_excludes_first hf hc hcmem hfK hcK hmK hwcL0).1
  obtain ⟨_nx,k,_mc,hVlo,_hxJ,hST,hTV,_hadv,_hrec,h1415,_hklo,_hkhi,_hxTlo,_hxThi,
      hxV,_hxVlo,hxVT,_hcT,_hcVT,_hcrec,hyVP,_hyTc,_hyVc,_hxVc,_hresV⟩ :=
    N8Review.ClaudeTailNativeRecaptureMapDec4CoreV1.actual_word_fresh_x hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hxf hxb hHlo hHhi
      hwxH hJ hwBJ hK hcK hfK hmK hL hwcL hM hwbM hN
      hwyN hP hwcP hR hwfR hS hwcS hT hxS hxT hV hmTV
  obtain ⟨kf,hfS,_hST',_hcTS,hfTS,hfTc⟩ := f_clear_at_T hc hf hfc3 hwfR hS hwcS hT
  obtain ⟨mf,hadvf,hfW0,hrecf,hf23,h83,_hVW0,_hfWV0⟩ :=
    old_reader_return_in_slow_step hf hx hST hTV hfS hfTS hxVT hwfV
  have hfW : f*W=(mf:ℝ)+1/8 := by rw [hW]; exact hfW0
  obtain ⟨ny,hny⟩ := own_phase hy hwyN
  have hyP : y*P=(ny:ℝ)+1/8 := by rw [hP]; exact hny
  have hPR : P<R := by rw [hR]; exact lt_nextOpening hc hwcP
  have hRS : R<S := by rw [hS]; exact lt_nextOpening hf hwfR
  have hPV : P<V := hPR.trans (hRS.trans (hST.trans hTV))
  obtain ⟨hVW,hfWV,hxWV,hyWP,hfWc,hxWc,hyWc,hslow,hres⟩ :=
    selected_step_retains2 hmin hf hx hy (show (0:ℝ)<7/15 by norm_num)
      (show (0:ℝ)<1/2 by norm_num)
      (show x≤(7/15)*f by linarith only [hxf])
      (show y≤(1/2)*f by linarith only [h1415,hxf])
      (le_refl V) hPV.le hxV hyP
      (show x*(V-V)≤0 from le_of_eq (by ring))
      (show y*(V-P)≤10/21 from hyVP.le)
      (by norm_num) (by norm_num) hwfV hW hmVW
  have h1ret : (1:ℝ)∈ds → InWay 1 V → ¬InWay 1 W :=
    fun h1 hw1 => hslow 1 h1 hw1 (by linarith only [hxf,hx1])
  have hWlo : 1/8<W := by linarith only [hVlo,hVW]
  exact ⟨⟨hmKL,hmLM,hmMN,hmNP,hmPR,hmRS,hmST,hmTV,hmVW⟩,
    kf,mf,k,ny,hfc3,h1415,hWlo,hPV,hVW,hfS,hfTS,hfTc,hadvf,hrecf,hf23,h83,
    hfW,hfWV,hxV,hyP,by linarith only [hxWV],by linarith only [hyWP],
    hfWc,hxWc,hyWc,h1ret,hslow,hres⟩

/-- c actually selected at W (W -> Z = nextOpening c W); no c history used. -/
theorem c_selected_at_W {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {c f x y P V W Z : ℝ} {mf k ny : ℤ}
    (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hPV : P<V) (hVW : V<W)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hxWV : x*(W-V)<7/60) (hyWP : y*(W-P)<101/168)
    (hwcW : InWay c W) (hZ : Z=nextOpening c W) (hmWZ : IsMove ds W Z) :
    ∃ mc : ℤ, c*Z=(mc:ℝ)+1/8 ∧ W<Z ∧ c*(Z-W)<1/4 ∧
      f*(Z-W)<1/12 ∧ x*(Z-V)<7/45 ∧ y*(Z-P)<9/14 ∧
      ¬InWay c Z ∧ ¬InWay f Z ∧ ¬InWay x Z ∧ ¬InWay y Z ∧
      ((1:ℝ)∈ds → InWay 1 W → ¬InWay 1 Z) ∧
      (∀ s∈ds, InWay s W → s<3*c → ¬InWay s Z) ∧
      (Fresh.Cascade.LonelyAt ds Z ∨ ∃ r∈ds, InWay r Z ∧
        IsMove ds Z (nextOpening r Z) ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r W → 3*c≤r)) := by
  obtain ⟨mc,hmc⟩ := own_phase hc hwcW
  have hcZ : c*Z=(mc:ℝ)+1/8 := by rw [hZ]; exact hmc
  obtain ⟨hWZ,hcZW,htf,htx,hty,hcc,hfc,hxc,hyc,hslow,hres⟩ :=
    selected_step_retains3 hmin hc hf hx hy (show (0:ℝ)<1/3 by norm_num)
      (show (0:ℝ)<7/45 by norm_num) (show (0:ℝ)<1/6 by norm_num)
      (show f≤(1/3)*c by linarith only [hfc3])
      (show x≤(7/45)*c by linarith only [hxf,hfc3])
      (show y≤(1/6)*c by linarith only [h1415,hxf,hfc3])
      (le_refl W) hVW.le (hPV.trans hVW).le hfW hxV hyP
      (show f*(W-W)≤0 from le_of_eq (by ring))
      (show x*(W-V)≤7/60 from hxWV.le)
      (show y*(W-P)≤101/168 from hyWP.le)
      (by norm_num) (by norm_num) (by norm_num) hwcW hZ hmWZ
  exact ⟨mc,hcZ,hWZ,hcZW,by linarith only [htf],by linarith only [htx],
    by linarith only [hty],hcc,hfc,hxc,hyc,
    fun h1 hw1 => hslow 1 h1 hw1 (by linarith only [hfc3,hxf,hx1]),hslow,hres⟩

/-- b actually selected at Z right after a c step (c's own phase at Z), with
named budgets for f, x, y. -/
theorem b_after_c_step {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Z Q gf gx gy : ℝ} {mf k ny mc : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hWZ : W≤Z) (hVZ : V≤Z) (hPZ : P≤Z)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hcZ : c*Z=(mc:ℝ)+1/8)
    (hgf : f*(Z-W)≤gf) (hgx : x*(Z-V)≤gx) (hgy : y*(Z-P)≤gy)
    (hsf : gf+(1/9)*(1/4)≤3/4) (hsx : gx+(7/135)*(1/4)≤3/4)
    (hsy : gy+(1/18)*(1/4)≤3/4)
    (hwbZ : InWay b Z) (hQ : Q=nextOpening b Z) (hmZQ : IsMove ds Z Q) :
    Z<Q ∧ b*(Q-Z)<1/4 ∧ f*(Q-W)<gf+(1/9)*(1/4) ∧
      x*(Q-V)<gx+(7/135)*(1/4) ∧ y*(Q-P)<gy+(1/18)*(1/4) ∧ c*(Q-Z)<1/12 ∧
      ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
      ((1:ℝ)∈ds → InWay 1 Z → ¬InWay 1 Q) ∧
      (∀ s∈ds, InWay s Z → s<3*b → ¬InWay s Q) ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r Z → 3*b≤r)) := by
  obtain ⟨hZQ,hbQZ,htf,htx,hty,hbc,hfc,hxc,hyc,hslow,hd⟩ :=
    selected_step_retains3 hmin hb hf hx hy (show (0:ℝ)<1/9 by norm_num)
      (show (0:ℝ)<7/135 by norm_num) (show (0:ℝ)<1/18 by norm_num)
      (show f≤(1/9)*b by linarith only [hfc3,hcb])
      (show x≤(7/135)*b by linarith only [hxf,hfc3,hcb])
      (show y≤(1/18)*b by linarith only [h1415,hxf,hfc3,hcb])
      hWZ hVZ hPZ hfW hxV hyP hgf hgx hgy hsf hsx hsy hwbZ hQ hmZQ
  obtain ⟨htc,hcc⟩ := retained_with_budget hc (show (0:ℝ)<1/3 by norm_num)
    (show c≤(1/3)*b by linarith only [hcb]) (le_refl Z) hZQ hcZ
    (show c*(Z-Z)≤0 from le_of_eq (by ring)) hbQZ (by norm_num)
  have hres : Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
      IsMove ds Q (nextOpening r Q) ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
      (InWay r Z → 3*b≤r) := by
    rcases hd with hl | ⟨r,hr,hwr,hmr,hrb,hrf,hrx,hry,hrZ⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrb,?_,hrf,hrx,hry,hrZ⟩
      intro he
      subst r
      exact hcc hwr
  exact ⟨hZQ,hbQZ,htf,htx,hty,by linarith only [htc],hbc,hcc,hfc,hxc,hyc,
    fun h1 hw1 => hslow 1 h1 hw1 (by linarith only [hcb,hfc3,hxf,hx1]),hslow,hres⟩

/-- b actually selected at W (W -> Z = nextOpening b W). c active at W is
cleared by the maximum; c can be the next selector only if c was clear at W. -/
theorem b_selected_at_W {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Z : ℝ} {mf k ny : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcmem : c∈ds)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hPV : P<V) (hVW : V<W)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hxWV : x*(W-V)<7/60) (hyWP : y*(W-P)<101/168)
    (hwbW : InWay b W) (hZ : Z=nextOpening b W) (hmWZ : IsMove ds W Z) :
    ∃ mb : ℤ, b*Z=(mb:ℝ)+1/8 ∧ W<Z ∧ b*(Z-W)<1/4 ∧
      f*(Z-W)<1/36 ∧ x*(Z-V)<7/54 ∧ y*(Z-P)<155/252 ∧
      ¬InWay b Z ∧ ¬InWay f Z ∧ ¬InWay x Z ∧ ¬InWay y Z ∧
      (InWay c W → ¬InWay c Z) ∧
      ((1:ℝ)∈ds → InWay 1 W → ¬InWay 1 Z) ∧
      (∀ s∈ds, InWay s W → s<3*b → ¬InWay s Z) ∧
      (Fresh.Cascade.LonelyAt ds Z ∨ ∃ r∈ds, InWay r Z ∧
        IsMove ds Z (nextOpening r Z) ∧ r≠b ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (r=c → ¬InWay c W) ∧ (InWay r W → 3*b≤r)) := by
  obtain ⟨mb,hmb⟩ := own_phase hb hwbW
  have hbZ : b*Z=(mb:ℝ)+1/8 := by rw [hZ]; exact hmb
  obtain ⟨hWZ,hbZW,htf,htx,hty,hbc,hfc,hxc,hyc,hslow,hd⟩ :=
    selected_step_retains3 hmin hb hf hx hy (show (0:ℝ)<1/9 by norm_num)
      (show (0:ℝ)<7/135 by norm_num) (show (0:ℝ)<1/18 by norm_num)
      (show f≤(1/9)*b by linarith only [hfc3,hcb])
      (show x≤(7/135)*b by linarith only [hxf,hfc3,hcb])
      (show y≤(1/18)*b by linarith only [h1415,hxf,hfc3,hcb])
      (le_refl W) hVW.le (hPV.trans hVW).le hfW hxV hyP
      (show f*(W-W)≤0 from le_of_eq (by ring))
      (show x*(W-V)≤7/60 from hxWV.le)
      (show y*(W-P)≤101/168 from hyWP.le)
      (by norm_num) (by norm_num) (by norm_num) hwbW hZ hmWZ
  have hcret : InWay c W → ¬InWay c Z :=
    fun hw => hslow c hcmem hw (by linarith only [hcb,hc])
  have hres : Fresh.Cascade.LonelyAt ds Z ∨ ∃ r∈ds, InWay r Z ∧
      IsMove ds Z (nextOpening r Z) ∧ r≠b ∧ r≠f ∧ r≠x ∧ r≠y ∧
      (r=c → ¬InWay c W) ∧ (InWay r W → 3*b≤r) := by
    rcases hd with hl | ⟨r,hr,hwr,hmr,hrb,hrf,hrx,hry,hrW⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrb,hrf,hrx,hry,?_,hrW⟩
      intro he hw
      subst r
      have h3 := hrW hw
      linarith only [h3,hcb,hc]
  exact ⟨mb,hbZ,hWZ,hbZW,by linarith only [htf],by linarith only [htx],
    by linarith only [hty],hbc,hfc,hxc,hyc,hcret,
    fun h1 hw1 => hslow 1 h1 hw1 (by linarith only [hcb,hfc3,hxf,hx1]),hslow,hres⟩

/-- c clear at W, in way at b's opening Z, actually selected Z -> Q: the
fourth instance (b,c,W,Z,Q) of `slow_entry_after_fast_step`; f, x, y kept. -/
theorem c_fresh_at_b_opening {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Z Q : ℝ} {mf k ny : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hPW : P≤W) (hVW : V≤W)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hfZW : f*(Z-W)<1/36) (hxZV : x*(Z-V)<7/54) (hyZP : y*(Z-P)<155/252)
    (hwbW : InWay b W) (hZ : Z=nextOpening b W) (hmWZ : IsMove ds W Z)
    (hcW : ¬InWay c W) (hcZ : InWay c Z)
    (hQ : Q=nextOpening c Z) (hmZQ : IsMove ds Z Q) :
    IsMove ds W Z ∧ ∃ mb kc : ℤ, b*Z=(mb:ℝ)+1/8 ∧ c*Q=(kc:ℝ)+1/8 ∧ W<Z ∧ Z<Q ∧
      (kc:ℝ)-1/8-1/12<c*W ∧ c*W≤(kc:ℝ)-1/8 ∧
      (kc:ℝ)-1/8<c*Z ∧ c*Z<(kc:ℝ)-1/24 ∧
      1/6<c*(Q-Z) ∧ c*(Q-Z)<1/4 ∧ 1/2<b*(Q-Z) ∧ (InWay b Q → 3/4<b*(Q-Z)) ∧
      f*(Q-W)<1/9 ∧ x*(Q-V)<91/540 ∧ y*(Q-P)<331/504 ∧
      ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
      ((1:ℝ)∈ds → InWay 1 Z → ¬InWay 1 Q) ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r Z → 3*c≤r)) := by
  obtain ⟨mb,kc,hbZ,hcQ,hWZ,hZQ,_hgap,hklo,hkhi,hcZlo,hcZhi,hcQZlo,hcQZ,hbQZ,
      hbrec,_hbZc,hcQc,hd⟩ :=
    N8Review.ClaudeTailNativeRecaptureMapDec4CoreV1.slow_entry_after_fast_step hmin
      hb hc (show 3*c≤b by linarith only [hcb]) hwbW hZ hcW hcZ hQ hmZQ
  obtain ⟨htf,hfc⟩ := retained_with_budget hf (show (0:ℝ)<1/3 by norm_num)
    (show f≤(1/3)*c by linarith only [hfc3]) hWZ.le hZQ hfW
    (show f*(Z-W)≤1/36 from hfZW.le) hcQZ (by norm_num)
  obtain ⟨htx,hxc⟩ := retained_with_budget hx (show (0:ℝ)<7/45 by norm_num)
    (show x≤(7/45)*c by linarith only [hxf,hfc3]) (hVW.trans hWZ.le) hZQ hxV
    (show x*(Z-V)≤7/54 from hxZV.le) hcQZ (by norm_num)
  obtain ⟨hty,hyc⟩ := retained_with_budget hy (show (0:ℝ)<1/6 by norm_num)
    (show y≤(1/6)*c by linarith only [h1415,hxf,hfc3]) (hPW.trans hWZ.le) hZQ hyP
    (show y*(Z-P)≤155/252 from hyZP.le) hcQZ (by norm_num)
  have h1ret : (1:ℝ)∈ds → InWay 1 Z → ¬InWay 1 Q := by
    intro h1 hw1
    have hm' : IsMove ds Z (nextOpening c Z) := by rw [← hQ]; exact hmZQ
    have h := retained_under_max hc (by norm_num) h1 hcZ hw1 hm'
      (by linarith only [hfc3,hxf,hx1])
    rw [← hQ] at h
    exact h
  have hres : Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
      IsMove ds Q (nextOpening r Q) ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
      (InWay r Z → 3*c≤r) := by
    rcases hd with hl | ⟨r,hr,hwr,hmr,hrc,hrZ⟩
    · exact Or.inl hl
    · refine Or.inr ⟨r,hr,hwr,hmr,hrc,?_,?_,?_,hrZ⟩
      · intro he
        subst r
        exact hfc hwr
      · intro he
        subst r
        exact hxc hwr
      · intro he
        subst r
        exact hyc hwr
  exact ⟨hmWZ,mb,kc,hbZ,hcQ,hWZ,hZQ,hklo,hkhi,hcZlo,hcZhi,hcQZlo,hcQZ,hbQZ,hbrec,
    by linarith only [htf],by linarith only [htx],by linarith only [hty],
    hcQc,hfc,hxc,hyc,h1ret,hres⟩

/-- Chain W -c-> Z -b-> Q: all five named readers clear at Q; the selector at Q
is outside {b,c,f,x,y} or Q is lonely. -/
theorem chain_c_then_b {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Z Q : ℝ} {mf k ny : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hPV : P<V) (hVW : V<W)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hxWV : x*(W-V)<7/60) (hyWP : y*(W-P)<101/168)
    (hwcW : InWay c W) (hZ : Z=nextOpening c W) (hmWZ : IsMove ds W Z)
    (hwbZ : InWay b Z) (hQ : Q=nextOpening b Z) (hmZQ : IsMove ds Z Q) :
    IsMove ds W Z ∧ IsMove ds Z Q ∧ W<Z ∧ Z<Q ∧
      f*(Q-W)<1/9 ∧ x*(Q-V)<91/540 ∧ y*(Q-P)<331/504 ∧ c*(Q-Z)<1/12 ∧
      ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
      ((1:ℝ)∈ds → InWay 1 Z → ¬InWay 1 Q) ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r Z → 3*b≤r)) := by
  obtain ⟨mc,hcZ,hWZ,_hcZW,hfZW,hxZV,hyZP,_hcc,_hfc,_hxc,_hyc,_h1Z,_hslowZ,_hresZ⟩ :=
    c_selected_at_W hmin hc hf hx hy hx1 hfc3 hxf h1415 hPV hVW hfW hxV hyP
      hxWV hyWP hwcW hZ hmWZ
  obtain ⟨hZQ,_hbQZ,htf,htx,hty,hcQZ,hbc,hcc,hfc,hxc,hyc,h1Q,_hslowQ,hresQ⟩ :=
    b_after_c_step hmin hb hc hf hx hy hx1 hcb hfc3 hxf h1415 hWZ.le
      (hVW.le.trans hWZ.le) ((hPV.trans hVW).le.trans hWZ.le) hfW hxV hyP hcZ
      (show f*(Z-W)≤1/12 from hfZW.le) (show x*(Z-V)≤7/45 from hxZV.le)
      (show y*(Z-P)≤9/14 from hyZP.le) (by norm_num) (by norm_num) (by norm_num)
      hwbZ hQ hmZQ
  exact ⟨hmWZ,hmZQ,hWZ,hZQ,by linarith only [htf],by linarith only [htx],
    by linarith only [hty],hcQZ,hbc,hcc,hfc,hxc,hyc,h1Q,hresQ⟩

/-- Chain W -b-> Z -c-> Q with c entering at b's opening: c clear at W is
derived from the actual b step; f, x, y clear at Q. -/
theorem chain_b_then_c {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Z Q : ℝ} {mf k ny : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcmem : c∈ds)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hPV : P<V) (hVW : V<W)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hxWV : x*(W-V)<7/60) (hyWP : y*(W-P)<101/168)
    (hwbW : InWay b W) (hZ : Z=nextOpening b W) (hmWZ : IsMove ds W Z)
    (hcZ : InWay c Z) (hQ : Q=nextOpening c Z) (hmZQ : IsMove ds Z Q) :
    IsMove ds W Z ∧ IsMove ds Z Q ∧ ¬InWay c W ∧
      ∃ mb kc : ℤ, b*Z=(mb:ℝ)+1/8 ∧ c*Q=(kc:ℝ)+1/8 ∧ W<Z ∧ Z<Q ∧
      f*(Q-W)<1/9 ∧ x*(Q-V)<91/540 ∧ y*(Q-P)<331/504 ∧
      1/2<b*(Q-Z) ∧ (InWay b Q → 3/4<b*(Q-Z)) ∧
      ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
      ((1:ℝ)∈ds → InWay 1 Z → ¬InWay 1 Q) ∧
      (Fresh.Cascade.LonelyAt ds Q ∨ ∃ r∈ds, InWay r Q ∧
        IsMove ds Q (nextOpening r Q) ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r Z → 3*c≤r)) := by
  obtain ⟨_mb0,_hbZ0,_hWZ0,_hbZW,hfZW,hxZV,hyZP,_hbc,_hfc,_hxc,_hyc,hcret,_h1Z,
      _hslowZ,_hresZ⟩ :=
    b_selected_at_W hmin hb hc hf hx hy hx1 hcmem hcb hfc3 hxf h1415 hPV hVW
      hfW hxV hyP hxWV hyWP hwbW hZ hmWZ
  have hcW : ¬InWay c W := fun hw => hcret hw hcZ
  obtain ⟨_hmWZ',mb,kc,hbZ,hcQ,hWZ,hZQ,_hklo,_hkhi,_hcZlo,_hcZhi,_hcQZlo,_hcQZ,
      hbQZ,hbrec,htf,htx,hty,hcQc,hfc,hxc,hyc,h1Q,hresQ⟩ :=
    c_fresh_at_b_opening hmin hb hc hf hx hy hx1 hcb hfc3 hxf h1415
      (hPV.trans hVW).le hVW.le hfW hxV hyP hfZW hxZV hyZP hwbW hZ hmWZ
      hcW hcZ hQ hmZQ
  exact ⟨hmWZ,hmZQ,hcW,mb,kc,hbZ,hcQ,hWZ,hZQ,htf,htx,hty,hbQZ,hbrec,
    hcQc,hfc,hxc,hyc,h1Q,hresQ⟩

/-- After W -b-> Z -c-> Q, b recaptured at Q (b(Q - Z) > 3/4 is then forced)
and actually selected Q -> Q': all five named readers clear at Q'. -/
theorem b_return_after_b_then_c {ds : Finset ℝ} (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y P V W Q Q' : ℝ} {mf k ny kc : ℤ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f) (hx : 0<x) (hy : 0<y) (hx1 : 1≤x)
    (hcb : 3*c<b) (hfc3 : 3*f<c) (hxf : 15*x<7*f) (h1415 : 14*y<15*x)
    (hWQ : W≤Q) (hVQ : V≤Q) (hPQ : P≤Q)
    (hfW : f*W=(mf:ℝ)+1/8) (hxV : x*V=(k:ℝ)+1/8) (hyP : y*P=(ny:ℝ)+1/8)
    (hcQ : c*Q=(kc:ℝ)+1/8)
    (hfQW : f*(Q-W)<1/9) (hxQV : x*(Q-V)<91/540) (hyQP : y*(Q-P)<331/504)
    (hwbQ : InWay b Q) (hQ' : Q'=nextOpening b Q) (hmQQ' : IsMove ds Q Q') :
    IsMove ds Q Q' ∧ Q<Q' ∧ f*(Q'-W)<5/36 ∧ x*(Q'-V)<49/270 ∧
      y*(Q'-P)<169/252 ∧ c*(Q'-Q)<1/12 ∧
      ¬InWay b Q' ∧ ¬InWay c Q' ∧ ¬InWay f Q' ∧ ¬InWay x Q' ∧ ¬InWay y Q' ∧
      ((1:ℝ)∈ds → InWay 1 Q → ¬InWay 1 Q') ∧
      (Fresh.Cascade.LonelyAt ds Q' ∨ ∃ r∈ds, InWay r Q' ∧
        IsMove ds Q' (nextOpening r Q') ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r Q → 3*b≤r)) := by
  obtain ⟨hQQ',_hbprod,htf,htx,hty,hcQ'Q,hbc,hcc,hfc,hxc,hyc,h1,_hslow,hres⟩ :=
    b_after_c_step hmin hb hc hf hx hy hx1 hcb hfc3 hxf h1415 hWQ hVQ hPQ
      hfW hxV hyP hcQ (show f*(Q-W)≤1/9 from hfQW.le)
      (show x*(Q-V)≤91/540 from hxQV.le) (show y*(Q-P)≤331/504 from hyQP.le)
      (by norm_num) (by norm_num) (by norm_num) hwbQ hQ' hmQQ'
  exact ⟨hmQQ',hQQ',by linarith only [htf],by linarith only [htx],
    by linarith only [hty],hcQ'Q,hbc,hcc,hfc,hxc,hyc,h1,hres⟩

#print axioms opening_gap
#print axioms own_phase
#print axioms ratio_travel
#print axioms ratio_travel_le
#print axioms clear_after_phase
#print axioms recapture_window
#print axioms int_step
#print axioms f_clear_at_T
#print axioms old_reader_return_in_slow_step
#print axioms retained_with_budget
#print axioms selected_step_retains2
#print axioms selected_step_retains3
#print axioms actual_word_f_return_at_V
#print axioms c_selected_at_W
#print axioms b_after_c_step
#print axioms b_selected_at_W
#print axioms c_fresh_at_b_opening
#print axioms chain_c_then_b
#print axioms chain_b_then_c
#print axioms b_return_after_b_then_c

end N8Review.ClaudeTailAfterXFastReturnDec4CoreV1
