import ClaudeTailFreshYRecaptureDec4CoreV2
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-FRESH-Y-RECAPTURE). NOT
compiled here; root owns the compiler.

Raw-prefix producer join for the c-recapture branch. Inputs: the raw B…J
prefix exactly as in the accepted `ClaudeTailKFReturnDec4JoinV2`, the actual
b move to K, c and f active at K, f selected, c active at L,
M = nextOpening c L with b active at M, N = nextOpening b M, y active at N,
P = nextOpening y N, c in way at P and actually selected.
V3 explicitly requires and returns the actual L->M, M->N and N->P moves;
these are supplied branch witnesses, not inferred from opening identities. Ratios come from
the same paid calls as JoinV2; the H window is JoinV2's public
`actual_H_window`. `NoFirstClear` is the chosen conditional tail state (a
hypothesis); via JoinV2's `tail_state_excludes_lonely` it removes a lonely R
only strictly inside (1/8,7/8); a lonely R at or after 7/8 stays explicit.
-/

namespace N8Review.ClaudeTailFreshYRecaptureDec4JoinV3
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

theorem actual_prefix_c_recapture_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hxb : x≠b) (hxc : x≠c) (hxf : x≠f) (hx1 : x≠1)
    (hb19 : 19<b) (hc19 : 19/3<c) (hcb : 3*c<b)
    (hElo : 1/8<E) (hEhi : E<1/3)
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) (hD : D=nextOpening b C)
    (hwfD : InWay f D) (hE : E=nextOpening f D) (hmDE : IsMove ds D E)
    (hwbE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwcF : InWay c F)
    (hfreshC : ¬InWay f C)
    (hclearcE : ¬InWay c E)
    (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) (hK : K=nextOpening b J) (hmJK : IsMove ds J K)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmKL : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M) (hN : N=nextOpening b M)
    (hwyN : InWay y N) (hP : P=nextOpening y N)
    (hmLM : IsMove ds L M) (hmMN : IsMove ds M N) (hmNP : IsMove ds N P)
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P)) :
    IsMove ds L M ∧ IsMove ds M N ∧ IsMove ds N P ∧
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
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
      ((Fresh.Cascade.LonelyAt ds R ∧ 7/8≤R) ∨ ∃ r∈ds, InWay r R ∧
        IsMove ds R (nextOpening r R) ∧ r≠c ∧ r≠y ∧ (InWay r P → 3*c≤r)) := by
  refine ⟨hmLM, hmMN, hmNP, ?_⟩
  have hb : 0<b := by linarith only [hmin b hbmem]
  have hc : 0<c := by linarith only [hmin c hcmem]
  have hf : 0<f := by linarith only [hmin f hfmem]
  have hratios := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
    hwbE hF hwcF hcb hfreshC hclearcE
  have hlate := actual_bcf_history_b_return_forces_late_x hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hElo hEhi
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ
  have hfull := actual_history_fresh_returns_separate_from_x hmin
    hbmem hcmem hfmem hxmem hcb hratios.1 hlate.1
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ hK hmJK hcK hfK
  have hHwin := N8Review.ClaudeTailKFReturnDec4JoinV2.actual_H_window
    hb19 hc19 hElo hEhi hwbE hF hwcF hG hwBG hH
  obtain ⟨R,nc,mc,hR,hmPR,hPR,hRgap,hPlo,hRhi,hcM,hcR,hadv,hrec,hcy8,hyRP,
      hcRc,hyR,hfret,hxret,h1P,hfstrip,hxstrip,h1fresh,hres⟩ :=
    N8Review.ClaudeTailFreshYRecaptureDec4CoreV2.c_recapture_selected_step hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hwyN hP hwcP hmP
  have hRlo : 1/8<R := by linarith only [hPlo,hPR]
  have hres' : (Fresh.Cascade.LonelyAt ds R ∧ 7/8≤R) ∨ ∃ r∈ds, InWay r R ∧
      IsMove ds R (nextOpening r R) ∧ r≠c ∧ r≠y ∧ (InWay r P → 3*c≤r) := by
    rcases hres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hRlo h hl)⟩
    · exact Or.inr hst
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,R,nc,mc,hR,hmPR,hPR,hRgap,hPlo,hRhi,hcM,hcR,
    hadv,hrec,hcy8,hyRP,hcRc,hyR,hfret,hxret,h1P,hfstrip,hxstrip,h1fresh,hres'⟩

#print axioms actual_prefix_c_recapture_join

end N8Review.ClaudeTailFreshYRecaptureDec4JoinV3
