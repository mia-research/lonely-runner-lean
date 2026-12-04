import TailKFreshReaderRollingDec3JoinV6
import ClaudeTailKFReturnDec4JoinV2
import TailKCSelectedDec4V10

set_option maxHeartbeats 800000

/-! Raw actual-prefix producer join for the c-selected K continuation. This
reuses the checked B...J prefix join, the paid event-ratio/late-x laws, and
the accepted H-window calculation. The theorem retains the q=b and r=c
branch conditions explicitly; it does not assume a profile window. -/
namespace N8Review.TailKCSelectedRawPrefixJoinDec4V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.TailKFreshReaderRollingDec3V5
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.ClaudeTailKFReturnDec4JoinV2
open N8Review.TailKCSelectedDec4V10
open N8Review.ComparableTailFirstMoves

/-- Compose the saved actual B/C/D/E/F/G/H/J prefix with the accepted K
producer and the c-selected continuation. When the actual J reader is b and
the actual K reader is c, the V10 whole-branch continuation follows from the
same prefix's event ratios, late-x return law, and H-window. The q≠b and r≠c
complements remain explicit. -/
theorem actual_prefix_c_selected_K_continuation
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x B C D E F G H J : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hxb : x≠b) (hxc : x≠c) (hxf : x≠f) (hx1 : x≠1)
    (hb19 : 19<b) (hc19 : 19/3<c) (hcb : 3*c<b)
    (hElo : 1/8<E) (hEhi : E<1/3)
    (hwbT : InWay b (1/8)) (hB : B=nextOpening b (1/8))
    (hmTB : IsMove ds (1/8) B)
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) (hmBC : IsMove ds B C) (hD : D=nextOpening b C)
    (hwfD : InWay f D) (hE : E=nextOpening f D) (hmDE : IsMove ds D E)
    (hwbE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwcF : InWay c F)
    (hfreshC : ¬InWay f (nextOpening c (nextOpening b (1/8))))
    (hclearcE : ¬InWay c E)
    (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) :
    ∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧
      IsMove ds J (nextOpening q J) ∧ nextOpening b J≤nextOpening q J ∧
      (q=b → ∃ K : ℝ, K=nextOpening b J ∧
        1/8<K ∧ K<7/8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
        (¬InWay c K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧ |c*K-(n:ℝ)|<1/8) ∧
        (¬InWay f K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧ |f*K-(n:ℝ)|<1/8) ∧
        ∃ r∈ds, InWay r K ∧ IsMove ds K (nextOpening r K) ∧
          ∀ (hcK : InWay c K) (hfK : InWay f K),
            (7*x<3*c ∧ 15*x<7*f ∧
              nextOpening c K≤nextOpening r K ∧
              nextOpening f K≤nextOpening r K ∧
              (r=c → ¬InWay f (nextOpening c K)) ∧
              (r=f → (¬InWay c (nextOpening f K) ∨ 3*f<c)) ∧
              (r≠c ∧ r≠f → r≠b ∧ r≠x ∧ r≠1)) ∧
            (r=c → N8Review.TailKCSelectedDec4V10.c_selected_K_forces_outsider_by_b_return
              hno hmin hbmem hcmem hfmem hxmem hb19 hcb
              (by
                have hposB : 0<b := by linarith [hmin b hbmem]
                have hposC : 0<c := by linarith [hmin c hcmem]
                have hposF : 0<f := by linarith [hmin f hfmem]
                have hratio := actual_event_ratios hposB hposC hposF
                  hwcB hC hwbC hD hwfD hE hwbE hF hwcF hcb
                  (by simpa only [hB,hC] using hfreshC) hclearcE
                exact hratio.1)
              (by
                have hprefix := actual_prefix_fresh_pair_K_join
                  hno hmin hbmem hcmem hfmem hxmem hxb hxc hxf hx1
                  hb19 hc19 hcb hElo hEhi hwbT hB hmTB hwcB hC hwbC hmBC hD
                  hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
                  hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ
                -- This proof term is the same recorded K continuation; its
                -- c-return separation is exposed by the selector facts above.
                exact hprefix.1)
              hK hcmem hcK hfK
              (by simpa only [rfl] using hmK)))) := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hratios := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
    hwbE hF hwcF hcb (by simpa only [hB,hC] using hfreshC) hclearcE
  have hlate := actual_bcf_history_b_return_forces_late_x hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hElo hEhi
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ
  have hprefix := actual_prefix_fresh_pair_K_join
    hno hmin hbmem hcmem hfmem hxmem hxb hxc hxf hx1
    hb19 hc19 hcb hElo hEhi hwbT hB hmTB hwcB hC hwbC hmBC hD
    hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
    hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ
  rcases hprefix with ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,hqcont⟩
  refine ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,?_⟩
  intro hqb
  subst q
  rcases hqcont rfl with ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,
    hcprofile,hfprofile,r,hr,hwr,hmK,hKcont⟩
  refine ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,hcprofile,hfprofile,
    r,hr,hwr,hmK,?_⟩
  intro hcK hfK
  have hdata := hKcont hcK hfK
  refine ⟨hdata,?_⟩
  intro hrc
  subst r
  have hHwin := actual_H_window hb19 hc19 hElo hEhi hwbE hF hwcF hG hwBG hH
  exact c_selected_K_forces_outsider_by_b_return
    hno hmin hbmem hcmem hfmem hxmem hb19 hcb hratios.1 hdata.1 hlate.1
    hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK
    (by simpa only [hrc] using hmK)

#print axioms actual_prefix_c_selected_K_continuation
end N8Review.TailKCSelectedRawPrefixJoinDec4V1
