import TailKCSelectedRawPrefixJoinDec4V6
import TailFreshOutsiderYClearMActiveNDec4V4

set_option maxHeartbeats 800000

/-! Connect the fresh-at-M/active-at-N endpoint result to the paid raw
B...J→K producer. The actual q and r witnesses are retained, so selector
 ties remain represented by their original witnesses.
V4: rebased onto TailFreshOutsiderYClearMActiveNDec4V4; the destructuring of
the producer's N-step disjunct now binds the M-selector (q=b) and the actual
N-selector separately (V3 bound the M-selector as the N-selector). -/
namespace N8Review.TailFreshOutsiderYClearMActiveNRawJoinDec4V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailKFreshReaderRollingDec3JoinV6
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.ClaudeTailKFReturnDec4JoinV2
open N8Review.TailKCSelectedRawPrefixJoinDec4V6
open N8Review.TailFreshOutsiderYClearMActiveNDec4V4
open N8Review.ComparableTailFirstMoves

private abbrev AtPResult (ds : Finset ℝ) (b c f x y P : ℝ) : Prop :=
    1/8<P ∧ P<7/8 ∧
      ¬InWay 1 P ∧ ¬InWay b P ∧ ¬InWay c P ∧
      ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧
        q≠1 ∧ q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠y

private abbrev FreshAtNOutcome (ds : Finset ℝ) (b c f x y K : ℝ) : Prop :=
  (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧
       q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1 ∧ q≠y) ∨
  (∃ M N z, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       z∈ds ∧ InWay z N ∧ IsMove ds N (nextOpening z N) ∧
       z≠1 ∧ z≠b ∧ z≠c ∧ z≠f ∧ z≠x ∧
       (z≠y ∨ (z=y ∧ (3*y≤b ∨ (b<3*y ∧
          ∃ P, P=nextOpening y N ∧ AtPResult ds b c f x y P)))))

/-- Raw-prefix continuation on the c-selected-K, b-selected-M branch. If the
actual N selector is a fresh y clear at M, the exact high/low speed split is
preserved: b<3y yields the all-six clear endpoint; 3y≤b remains explicit. -/
theorem actual_prefix_fresh_y_clear_M_active_N
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J : ℝ}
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
    (hwBJ : InWay b J)
    (hyclearM : ¬InWay y (nextOpening c (nextOpening b J))) :
    ∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧
      IsMove ds J (nextOpening q J) ∧ nextOpening b J≤nextOpening q J ∧
      (q=b → ∃ K : ℝ, K=nextOpening b J ∧
        1/8<K ∧ K<7/8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
        (¬InWay c K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧ |c*K-(n:ℝ)|<1/8) ∧
        (¬InWay f K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧ |f*K-(n:ℝ)|<1/8) ∧
        ∃ r∈ds, InWay r K ∧
          ∃ (hmK : IsMove ds K (nextOpening r K)),
          ∀ (hcK : InWay c K) (hfK : InWay f K),
            ∃ (hfc : 7*f<3*c) (hcx : 7*x<3*c) (hxb' : 3*x<b)
              (hHlo : 1/8<H) (hHhi : H<91/228),
              (r=c → FreshAtNOutcome ds b c f x y K)) := by
  have hraw :=
    N8Review.TailKCSelectedRawPrefixJoinDec4V6.actual_prefix_c_selected_K_continuation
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
  refine ⟨K,hK,hKlo,hKhi,hbclear,hxclear,h1clear,hcprofile,hfprofile,
    r,hr,hwr,hmK,?_⟩
  intro hcK hfK
  rcases hKcont hcK hfK with ⟨hfc,hcx,hxb',hHlo,hHhi,hV10fun⟩
  refine ⟨hfc,hcx,hxb',hHlo,hHhi,?_⟩
  intro hrc
  subst r
  have hV10 := hV10fun rfl
  rcases hV10 with hEarly | hReturn
  · rcases hEarly with ⟨M,q,hM,hMlo,hMhi,hcM,hfM,hxM,h1M,
      hqM,hwqM,hmqM,hqbM,hqcM,hqfM,hqxM,hq1M⟩
    have hyclearM' : ¬InWay y M := by rw [hM,hK]; exact hyclearM
    have hqyM : q≠y := by intro he; subst q; exact hyclearM' hwqM
    exact Or.inl ⟨M,q,hM,hMlo,hMhi,hcM,hfM,hxM,h1M,
      hqM,hwqM,hmqM,hqbM,hqcM,hqfM,hqxM,hq1M,hqyM⟩
  · -- Producer's second disjunct: ∃ M N qM, ... ∧ qM=b ∧ ... ∧ ∃ z∈ds, ...
    -- qM is the actual M-selector (b); z is the actual N-selector.
    rcases hReturn with ⟨M,N,qM,hM,hN,hMlo,hMhi,hqMb,hwbM,hmMN,
      hNlo,hNhi,hbN,hcN,hfN,hxN,h1N,z,hzm,hwz,hmz,hz1,hzb,hzc,hzf,hzx⟩
    have hyclearM' : ¬InWay y M := by rw [hM,hK]; exact hyclearM
    by_cases hzy : z=y
    · subst z
      by_cases hyhigh : b<3*y
      · have hP : (nextOpening y N)=nextOpening y N := rfl
        have hresult :=
          N8Review.TailFreshOutsiderYClearMActiveNDec4V4.fresh_entry_high_facet_endpoint
          hno hmin
          hbmem hcmem hfmem hxmem hzm hb19 hcb hfc hcx hxb'
          hHlo hHhi hwxH hJ hwBJ hK hcK hfK hmK hM hwbM hN hmMN
          hyclearM' hwz hP hmz hyhigh
        exact Or.inr ⟨M,N,y,hM,hN,hMlo,hMhi,hwbM,hmMN,hNlo,hNhi,
          hbN,hcN,hfN,hxN,h1N,hzm,hwz,hmz,hz1,hzb,hzc,hzf,hzx,
          Or.inr ⟨rfl,Or.inr ⟨hyhigh,⟨nextOpening y N,rfl,hresult⟩⟩⟩⟩
      · have hylow : 3*y≤b := le_of_not_gt hyhigh
        exact Or.inr ⟨M,N,y,hM,hN,hMlo,hMhi,hwbM,hmMN,hNlo,hNhi,
          hbN,hcN,hfN,hxN,h1N,hzm,hwz,hmz,hz1,hzb,hzc,hzf,hzx,
          Or.inr ⟨rfl,Or.inl hylow⟩⟩
    · exact Or.inr ⟨M,N,z,hM,hN,hMlo,hMhi,hwbM,hmMN,hNlo,hNhi,
        hbN,hcN,hfN,hxN,h1N,hzm,hwz,hmz,hz1,hzb,hzc,hzf,hzx,
        Or.inl hzy⟩

#print axioms AtPResult
#print axioms FreshAtNOutcome
#print axioms actual_prefix_fresh_y_clear_M_active_N
end N8Review.TailFreshOutsiderYClearMActiveNRawJoinDec4V4
