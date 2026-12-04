import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4
import TailKFreshReaderRollingDec3V5

set_option maxHeartbeats 800000

/-! Raw-prefix composition: rerun no new law, but explicitly connect the
accepted actual q=b prefix producer, its paid initial ratio/late-x derivations,
the full-history fresh-return separation, and the actual K maximum selector.
The both-active-at-K slice is resolved; q≠b and exactly-one-active-at-K are
retained as explicit complements. -/
namespace N8Review.TailKFreshReaderRollingDec3JoinV6
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.TailKFreshReaderRollingDec3V5
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5

/-- Compose the saved actual B/C/D/E/F/G/H/J prefix with the accepted
q=b-at-J continuation. In that same q=b branch, if both older readers
actually return at K, their speed separation is derived from the full event
history, and the selected K reader obeys the paid tie-safe pair-resolution
law. No clear-core condition is assumed. -/
theorem actual_prefix_fresh_pair_K_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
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
          (∀ (hcK : InWay c K) (hfK : InWay f K),
            7*x<3*c ∧ 15*x<7*f ∧
            nextOpening c K≤nextOpening r K ∧
            nextOpening f K≤nextOpening r K ∧
            (r=c → ¬InWay f (nextOpening c K)) ∧
            (r=f → (¬InWay c (nextOpening f K) ∨ 3*f<c)) ∧
            (r≠c ∧ r≠f → r≠b ∧ r≠x ∧ r≠1))) := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hfreshC' : ¬InWay f C := by simpa only [hB, hC] using hfreshC
  have hratios := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
    hwbE hF hwcF hcb hfreshC' hclearcE
  have hlate := actual_bcf_history_b_return_forces_late_x hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hElo hEhi
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ
  have hprefix := actual_prefix_qb_resolves_at_K hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwbT hB hmTB hwcB hC hwbC hmBC hD hwfD hE hmDE hwbE hF hmEF
    hwcF hfreshC hclearcE hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ
  rcases hprefix with ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,hcont⟩
  refine ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,?_⟩
  intro hqb
  subst q
  rcases hcont rfl with ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,
    hcprofile,hfprofile,r,hr,hwr,hmK,houtsider⟩
  have hmJK : IsMove ds J K := by simpa only [hK] using hmq
  have hsep : ∀ (hcK : InWay c K) (hfK : InWay f K),
      7*x<3*c ∧ 15*x<7*f := by
    intro hcK hfK
    have hfull := actual_history_fresh_returns_separate_from_x hmin
      hbmem hcmem hfmem hxmem hcb hratios.1 hlate.1
      hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
      hwxH hJ hmHJ hwBJ hK hmJK hcK hfK
    exact ⟨hfull.2.2.1,hfull.2.2.2⟩
  refine ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,hcprofile,hfprofile,
    r,hr,hwr,hmK,?_⟩
  intro hcK hfK
  have hresolution := fresh_pair_actual_K_resolution hc hf hcmem hfmem
    hbclear hxclear h1clear hratios.1 hcK hfK hr hwr hmK
  exact ⟨(hsep hcK hfK).1,(hsep hcK hfK).2,
    hresolution.1,hresolution.2.1,hresolution.2.2.1,
    hresolution.2.2.2.1,hresolution.2.2.2.2⟩

#print axioms actual_prefix_fresh_pair_K_join
end N8Review.TailKFreshReaderRollingDec3JoinV6
