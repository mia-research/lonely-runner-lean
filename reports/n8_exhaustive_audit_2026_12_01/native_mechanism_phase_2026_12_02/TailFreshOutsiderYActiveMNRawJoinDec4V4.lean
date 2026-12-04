import TailKCSelectedRawPrefixJoinDec4V6
import TailFreshOutsiderYActiveMNAdapterDec4V4

set_option maxHeartbeats 800000

/-! Full raw-prefix adapter for the active-at-M/N outsider slice. It calls the
accepted RawPrefixJoinV6 producer, preserves its actual q=b and r=c branches
(including ties), and passes only the producer-derived ratios/window into the
V10 result and y postprocessor. The fresh-y-at-N case with y clear at M is
outside this theorem. -/
namespace N8Review.TailFreshOutsiderYActiveMNRawJoinDec4V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.TailKFreshReaderRollingDec3V5
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.ClaudeTailKFReturnDec4JoinV2
open N8Review.TailKCSelectedDec4V10
open N8Review.TailKCSelectedRawPrefixJoinDec4V6
open N8Review.TailFreshOutsiderYActiveMNAdapterDec4V4
open N8Review.ComparableTailFirstMoves

private abbrev CSelectedOutcome (ds : Finset ℝ) (b c f x K : ℝ) : Prop :=
    (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠b ∧
       q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
    (∃ M N q, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ q=b ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       ∃ r∈ds, InWay r N ∧ IsMove ds N (nextOpening r N) ∧
         r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x)

private abbrev CoreAtP (ds : Finset ℝ) (b c f x y P : ℝ) : Prop :=
    3*b<y ∧ 1/8<P ∧ P<7/8 ∧
      ¬InWay 1 P ∧ ¬InWay b P ∧ ¬InWay c P ∧
      ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧
        q≠1 ∧ q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠y

private abbrev YPostprocessed (ds : Finset ℝ) (b c f x y K : ℝ) : Prop :=
    (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠b ∧
       q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
    (∃ M N z, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       z∈ds ∧ InWay z N ∧ IsMove ds N (nextOpening z N) ∧
       z≠1 ∧ z≠b ∧ z≠c ∧ z≠f ∧ z≠x ∧
       ((z≠y) ∨ (z=y ∧ ∃ P, P=nextOpening y N ∧
          CoreAtP ds b c f x y P)))

/-- The raw B...J prefix and accepted K producer, continued through V10 and
the active-at-M/N y opening. The raw selector witnesses remain existential;
the output does not choose among tied setters beyond the actual branch data. -/
theorem actual_raw_prefix_y_active_MN_continuation
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x y B C D E F G H J : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hymem : y∈ds)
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
        ∃ r∈ds, InWay r K ∧
          ∃ (hmK : IsMove ds K (nextOpening r K)),
          ∀ (hcK : InWay c K) (hfK : InWay f K),
            ∃ (hfc : 7*f<3*c) (hcx : 7*x<3*c) (hxb : 3*x<b)
              (hHlo : 1/8<H) (hHhi : H<91/228),
              (r=c → ∀ (hyM : InWay y (nextOpening c K)),
                ∃ (hV10 : CSelectedOutcome ds b c f x K),
                  hV10 ∧ YPostprocessed ds b c f x y K)) := by
  have hraw := N8Review.TailKCSelectedRawPrefixJoinDec4V6.actual_prefix_c_selected_K_continuation
    hno hmin hbmem hcmem hfmem hxmem hxb hxc hxf hx1
    hb19 hc19 hcb hElo hEhi hwbT hB hmTB hwcB hC hwbC hmBC hD
    hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
    hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ
  rcases hraw with ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,hqcont⟩
  refine ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,?_⟩
  intro hqb
  subst q
  rcases hqcont rfl with ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,
    hcprofile,hfprofile,r,hr,hwr,hmK,hKcont⟩
  refine ⟨K,hK,r,hr,hwr,hmK,?_⟩
  intro hcK hfK
  rcases hKcont hcK hfK with ⟨hfc,hcx,hxb,hHlo,hHhi,hV10fun⟩
  refine ⟨hfc,hcx,hxb,hHlo,hHhi,?_⟩
  intro hrc hyM
  subst r
  have hV10 : CSelectedOutcome ds b c f x K := hV10fun rfl
  have hPost := N8Review.TailFreshOutsiderYActiveMNAdapterDec4V4.active_y_MN_postprocess_c_selected_outcome
      hno hmin hbmem hcmem hfmem hxmem hymem hb19 hcb hfc hcx hxb
      hHlo hHhi hwxH hJ hwBJ hK hcK hfK hmK hyM hV10
  exact ⟨hV10,hPost⟩

#print axioms CSelectedOutcome
#print axioms YPostprocessed
#print axioms actual_raw_prefix_y_active_MN_continuation
end N8Review.TailFreshOutsiderYActiveMNRawJoinDec4V4
