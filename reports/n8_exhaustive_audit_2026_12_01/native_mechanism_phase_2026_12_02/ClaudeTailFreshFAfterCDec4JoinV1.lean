import ClaudeTailFreshFAfterCDec4CoreV1
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 9, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-FRESH-F-AFTER-C-RECAPTURE).
NOT compiled here; root owns the compiler.

Actual-word raw-prefix consumer. The intermediate actual selections
L -> M (c), M -> N (b) and N -> P (y) are SUPPLIED branch moves: they are
hypotheses of this join and are returned unchanged in its conclusion, so the
actual word is carried explicitly; they are not derived and the core does
not use them. P -> R (c) and R -> S (f) are actual moves used by the core.
`NoFirstClear` is the chosen conditional tail state; through JoinV2's
`tail_state_excludes_lonely` it removes a lonely S only strictly inside
(1/8,7/8); a lonely S at or after 7/8 stays explicit.
-/

namespace N8Review.ClaudeTailFreshFAfterCDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

theorem actual_word_fresh_f_after_c_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P R : ℝ}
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
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P))
    (hR : R=nextOpening c P)
    (hfP : ¬InWay f P) (hwfR : InWay f R) (hmR : IsMove ds R (nextOpening f R)) :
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
        IsMove ds S (nextOpening r S) ∧ r≠f ∧ r≠y ∧ (InWay r R → 3*f≤r)) := by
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
  obtain ⟨S,nf,kf,ny,mc,hS,hmPR,hmRS,hPlo,hPR,hRS,hSgap,hcLower,hcy8,h46,
      hfL,hfS,hadvf,hrecf,hstlo,hsthi,hfRlo,hfRhi,hfSRlo,hfSRhi,
      hcR,hcSR,hcrec,hyP,hySP,hfSc,hySc,hxret,h1ret,hres⟩ :=
    N8Review.ClaudeTailFreshFAfterCDec4CoreV1.fresh_f_after_c_recapture hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hwyN hP hwcP hmP hR hfP hwfR hmR
  have hSlo : 1/8<S := by linarith only [hPlo,hPR,hRS]
  have hres' : (Fresh.Cascade.LonelyAt ds S ∧ 7/8≤S) ∨ ∃ r∈ds, InWay r S ∧
      IsMove ds S (nextOpening r S) ∧ r≠f ∧ r≠y ∧ (InWay r R → 3*f≤r) := by
    rcases hres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hSlo h hl)⟩
    · exact Or.inr hst
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,⟨hmLM,hmMN,hmNP⟩,
    S,nf,kf,ny,mc,hS,hmPR,hmRS,hPlo,hPR,hRS,hSgap,hcLower,hcy8,h46,
    hfL,hfS,hadvf,hrecf,hstlo,hsthi,hfRlo,hfRhi,hfSRlo,hfSRhi,
    hcR,hcSR,hcrec,hyP,hySP,hfSc,hySc,hxret,h1ret,hres'⟩

#print axioms actual_word_fresh_f_after_c_join

end N8Review.ClaudeTailFreshFAfterCDec4JoinV1
