import TailFSelectedRecaptureAdapterDec4V3
import ClaudeTailFreshFAfterCDec4JoinV1
import ClaudeTailFreshYRecaptureDec4JoinV3

set_option maxHeartbeats 800000

namespace N8Review.TailFSelectedFreshFAfterCAdapterDec4V3
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves

abbrev FSelectedDerivedGuards (b c f x E : ℝ) : Prop :=
  (19:ℝ)<b ∧ (19:ℝ)/3<c ∧ 3*c<b ∧ (1:ℝ)/8<E ∧ E<1/3 ∧
    x≠b ∧ x≠c ∧ x≠f ∧ x≠1

abbrev FreshFAfterCOutcome (ds : Finset ℝ) (b c f x y B C D E F G H J K L M N P R : ℝ) : Prop :=
7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
    (IsMove ds L M ∧ IsMove ds M N ∧ IsMove ds N P) ∧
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
      ((Fresh.Cascade.LonelyAt ds S ∧ 7/8≤S) ∨ ∃ r∈ds, InWay r S ∧
        IsMove ds S (nextOpening r S) ∧ r≠f ∧ r≠y ∧ (InWay r R → 3*f≤r))

theorem actual_prefix_f_selected_fresh_f_consumer
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P R : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hwB : InWay b (1/8)) (hB : B=nextOpening b (1/8)) (hmTB : IsMove ds (1/8) B)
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
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P))
    (hR : R=nextOpening c P)
    (hfP : ¬InWay f P) (hwfR : InWay f R) (hmR : IsMove ds R (nextOpening f R))  :
    ((19:ℝ)<b ∧ (19:ℝ)/3<c ∧ 3*c<b ∧ (1:ℝ)/8<E ∧ E<1/3 ∧
      x≠b ∧ x≠c ∧ x≠f ∧ x≠1) ∧
    FreshFAfterCOutcome ds b c f x y B C D E F G H J K L M N P (nextOpening c P) := by
  have hderived := N8Review.TailFSelectedRecaptureAdapterDec4V3.actual_prefix_f_selected_c_recapture_discharge
    hno hmin hbmem hcmem hfmem hxmem hymem hwB hB hmTB
    hwcB hC hwbC hD hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
    hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ hK hmJK hcK hfK hmKL
    hL hwcL hM hwbM hN hwyN hP hmLM hmMN hmNP hwcP hmP
  have hguards : FSelectedDerivedGuards b c f x E := hderived.1
  rcases hguards with ⟨hb19,hc19,hcb,hElo,hEhi,hxb,hxc,hxf,hx1⟩
  have hRnorm : R=nextOpening c P := hR
  have hwfRnorm : InWay f (nextOpening c P) := by simpa only [hRnorm] using hwfR
  have hmRnorm : IsMove ds (nextOpening c P) (nextOpening f (nextOpening c P)) := by
    simpa only [hRnorm] using hmR
  have hfresh := N8Review.ClaudeTailFreshFAfterCDec4JoinV1.actual_word_fresh_f_after_c_join
    (R := nextOpening c P)
    hno hmin hbmem hcmem hfmem hxmem hymem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwcB hC hwbC hD hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
    hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ hK hmJK hcK hfK hmKL
    hL hwcL hM hmLM hwbM hN hmMN hwyN hP hmNP hwcP hmP
    (show nextOpening c P = nextOpening c P from rfl) hfP hwfRnorm hmRnorm
  exact ⟨⟨hb19,hc19,hcb,hElo,hEhi,hxb,hxc,hxf,hx1⟩,hfresh⟩

#print axioms actual_prefix_f_selected_fresh_f_consumer
end N8Review.TailFSelectedFreshFAfterCAdapterDec4V3
