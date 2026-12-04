import ClaudeTailNativeRecaptureMapDec4CoreV1
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-NATIVE-RECAPTURE-MAP).
NOT compiled here; root owns the compiler.

Actual-word raw-prefix consumer for the fresh-x branch. The actual selections
L -> M (c), M -> N (b), N -> P (y), P -> R (c), R -> S (f) and S -> T (c) are
SUPPLIED branch moves: hypotheses of this join, returned unchanged, not
derived, and not used by the core (the core uses only the opening identities
R = nextOpening c P, S = nextOpening f R, T = nextOpening c S). The actual
move T -> V (x) is used. `NoFirstClear` removes a lonely V only strictly
inside (1/8,7/8); a lonely V at or after 7/8 stays explicit as a witness.
-/

namespace N8Review.ClaudeTailNativeRecaptureMapDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

theorem actual_word_fresh_x_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P R S T V : ℝ}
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
    (hM : M=nextOpening c L) (hmLM : IsMove ds L M)
    (hwbM : InWay b M) (hN : N=nextOpening b M) (hmMN : IsMove ds M N)
    (hwyN : InWay y N) (hP : P=nextOpening y N) (hmNP : IsMove ds N P)
    (hwcP : InWay c P) (hR : R=nextOpening c P) (hmPR : IsMove ds P R)
    (hwfR : InWay f R) (hS : S=nextOpening f R) (hmRS : IsMove ds R S)
    (hwcS : InWay c S) (hT : T=nextOpening c S) (hmST : IsMove ds S T)
    (hxS : ¬InWay x S) (hxT : InWay x T)
    (hV : V=nextOpening x T) (hmTV : IsMove ds T V) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
    (IsMove ds L M ∧ IsMove ds M N ∧ IsMove ds N P ∧
      IsMove ds P R ∧ IsMove ds R S ∧ IsMove ds S T) ∧
    ∃ nx k mc : ℤ, 1/8<V ∧ x*J=(nx:ℝ)+1/8 ∧ S<T ∧ T<V ∧
      (nx:ℝ)+1≤(k:ℝ) ∧ 3/4<x*(T-J) ∧ 14*y<15*x ∧
      (k:ℝ)-1/8-7/180<x*S ∧ x*S≤(k:ℝ)-1/8 ∧
      (k:ℝ)-1/8<x*T ∧ x*T<(k:ℝ)-31/360 ∧
      x*V=(k:ℝ)+1/8 ∧ 19/90<x*(V-T) ∧ x*(V-T)<1/4 ∧
      c*T=(mc:ℝ)+1/8 ∧ 1/2<c*(V-T) ∧ (InWay c V → 3/4<c*(V-T)) ∧
      y*(V-P)<10/21 ∧ ¬InWay y T ∧ ¬InWay y V ∧ ¬InWay x V ∧
      ((Fresh.Cascade.LonelyAt ds V ∧ 7/8≤V) ∨ ∃ r∈ds, InWay r V ∧
        IsMove ds V (nextOpening r V) ∧ r≠x ∧ r≠y ∧ (InWay r T → 3*x≤r)) := by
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
  obtain ⟨nx,k,mc,hVlo,hxJ,hST,hTV,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hxV,
      hxVlo,hxVT,hcT,hcVT,hcrec,hyVP,hyTc,hyVc,hxVc,hres⟩ :=
    N8Review.ClaudeTailNativeRecaptureMapDec4CoreV1.actual_word_fresh_x hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hwyN hP hwcP hR hwfR hS hwcS hT hxS hxT hV hmTV
  have hres' : (Fresh.Cascade.LonelyAt ds V ∧ 7/8≤V) ∨ ∃ r∈ds, InWay r V ∧
      IsMove ds V (nextOpening r V) ∧ r≠x ∧ r≠y ∧ (InWay r T → 3*x≤r) := by
    rcases hres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hVlo h hl)⟩
    · exact Or.inr hst
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,⟨hmLM,hmMN,hmNP,hmPR,hmRS,hmST⟩,
    nx,k,mc,hVlo,hxJ,hST,hTV,hadv,hrec,h1415,hklo,hkhi,hxTlo,hxThi,hxV,
    hxVlo,hxVT,hcT,hcVT,hcrec,hyVP,hyTc,hyVc,hxVc,hres'⟩

#print axioms actual_word_fresh_x_join

end N8Review.ClaudeTailNativeRecaptureMapDec4JoinV1
