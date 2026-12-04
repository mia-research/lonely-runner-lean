import ClaudeTailFreshYLowDec4CoreV1
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-FRESH-Y-LOW). NOT compiled
here; root owns the compiler.

Raw-prefix producer joins for the low face. Inputs: the raw B…J prefix exactly
as in the accepted `ClaudeTailKFReturnDec4JoinV2`, the actual b move to K, c
and f active at K, f selected, c active at L, M = nextOpening c L with b
active at M, N = nextOpening b M, y clear at M, active and actually selected
at N, and 3y ≤ b. Ratios come from the same paid calls as JoinV2; the H
window is JoinV2's public `actual_H_window`. `NoFirstClear` is the chosen
conditional tail state (a hypothesis); through JoinV2's
`tail_state_excludes_lonely` it removes a lonely alternative only at an
instant strictly inside (1/8,7/8). A lonely instant at or after 7/8 stays an
explicit alternative: it is a valid witness, not excluded.
-/

namespace N8Review.ClaudeTailFreshYLowDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

/-- Whole low face, raw prefix: the state at P with the tail state applied. -/
theorem actual_prefix_fresh_low_state_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N : ℝ}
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
    (hyM : ¬InWay y M) (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hyb3 : 3*y≤b) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
    ∃ P : ℝ, ∃ n : ℤ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧
      P<2869/4332+7/60+7/180+1/76+1/4 ∧ y*P=(n:ℝ)+1/8 ∧
      1/6<y*(P-N) ∧ y*(P-N)<1/4 ∧ 1/2<b*(P-N) ∧ ¬InWay y P ∧
      (InWay b P → 3/4<b*(P-N)) ∧ (InWay 1 P → 7/8<P) ∧
      ((Fresh.Cascade.LonelyAt ds P ∧ 7/8≤P) ∨ ∃ r∈ds, InWay r P ∧
        IsMove ds P (nextOpening r P) ∧ r≠y) := by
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
  obtain ⟨P,n,hP,hmNP,_hNP,hPlo,hPhi,_hyNlo,_hyNhi,hyPph,hlo6,hhi4,hb2,hyP,
      hbrec,h1rec,hres⟩ :=
    N8Review.ClaudeTailFreshYLowDec4CoreV1.fresh_low_P_state hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hyM hwyN hmN hyb3
  have hres' : (Fresh.Cascade.LonelyAt ds P ∧ 7/8≤P) ∨ ∃ r∈ds, InWay r P ∧
      IsMove ds P (nextOpening r P) ∧ r≠y := by
    rcases hres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hPlo h hl)⟩
    · exact Or.inr hst
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,P,n,hP,hmNP,hPlo,hPhi,hyPph,hlo6,hhi4,hb2,
    hyP,hbrec,h1rec,hres'⟩

/-- Mid sub-face c ≤ y, raw prefix: P is never lonely under the tail state;
an actual outsider is selected at P, or b is selected and Q clears
b, c, f, x, y and is lonely at or after 7/8 or selects a reader outside
{b,c,f,x,y} (the anchor only if 7/8 < Q). -/
theorem actual_prefix_fresh_low_mid_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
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
    (hwyN : InWay y N) (hmN : IsMove ds N (nextOpening y N))
    (hcy : c≤y) (hyb3 : 3*y≤b) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧ P<595/684 ∧
      ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧ ¬InWay 1 P ∧
      ((∃ r∈ds, InWay r P ∧ IsMove ds P (nextOpening r P) ∧
          r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y) ∨
       (∃ Q : ℝ, Q=nextOpening b P ∧ InWay b P ∧ IsMove ds P Q ∧
          1/8<Q ∧ Q<151/171 ∧
          ¬InWay b Q ∧ ¬InWay c Q ∧ ¬InWay f Q ∧ ¬InWay x Q ∧ ¬InWay y Q ∧
          ((Fresh.Cascade.LonelyAt ds Q ∧ 7/8≤Q) ∨ ∃ r∈ds, InWay r Q ∧
            IsMove ds Q (nextOpening r Q) ∧
            r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y ∧ (r=1 → 7/8<Q)))) := by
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
  obtain ⟨P,hP,hmNP,hPlo,hPhi,hcP,hfP,hxP,hyP,h1P,hres⟩ :=
    N8Review.ClaudeTailFreshYLowDec4CoreV1.fresh_low_mid_facet hmin
      hbmem hcmem hfmem hxmem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hwyN hmN hcy hyb3
  have hP78 : P<7/8 := by linarith only [hPhi]
  refine ⟨hratios.1,hlate.1,hfull.2.2.2,P,hP,hmNP,hPlo,hPhi,hcP,hfP,hxP,hyP,h1P,?_⟩
  rcases hres with hl | hout | ⟨Q,hQ,hwbP,hmQ,hQlo,hQhi,hbQ,hcQ,hfQ,hxQ,hyQ,hQres⟩
  · exact absurd hl
      (N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hPlo hP78)
  · exact Or.inl hout
  · refine Or.inr ⟨Q,hQ,hwbP,hmQ,hQlo,hQhi,hbQ,hcQ,hfQ,hxQ,hyQ,?_⟩
    rcases hQres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hQlo h hl)⟩
    · exact Or.inr hst

#print axioms actual_prefix_fresh_low_state_join
#print axioms actual_prefix_fresh_low_mid_join

end N8Review.ClaudeTailFreshYLowDec4JoinV1
