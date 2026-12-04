import ClaudeTailAfterXFastReturnDec4CoreV1
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 6, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-AFTER-X-FAST-RETURN).
NOT compiled here; root owns the compiler.

Raw-prefix consumer for the actual word
K -f-> L -c-> M -b-> N -y-> P -c-> R -f-> S -c-> T -x-> V -f-> W.
Every transition is an explicit `IsMove` hypothesis and is returned unchanged.
f in way at V is the branch premise (kept conditional; its label advance and
8x < 3f are derived, not assumed). `NoFirstClear` removes a lonely W only
strictly inside (1/8,7/8); a lonely W at or after 7/8 stays as a witness.
-/

namespace N8Review.ClaudeTailAfterXFastReturnDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

theorem actual_word_after_x_f_return_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P R S T V W : ℝ}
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
    (hV : V=nextOpening x T) (hmTV : IsMove ds T V)
    (hwfV : InWay f V) (hW : W=nextOpening f V) (hmVW : IsMove ds V W) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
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
      ((Fresh.Cascade.LonelyAt ds W ∧ 7/8≤W) ∨ ∃ r∈ds, InWay r W ∧
        IsMove ds W (nextOpening r W) ∧ r≠f ∧ r≠x ∧ r≠y ∧
        (InWay r V → 3*f≤r)) := by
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
  obtain ⟨hmoves,kf,mf,k,ny,hfc3,h1415,hWlo,hPV,hVW,hfS,hfTS,hfTc,hadvf,hrecf,
      hf23,h83,hfW,hfWV,hxV,hyP,hxWV,hyWP,hfWc,hxWc,hyWc,h1ret,hslow,hres⟩ :=
    N8Review.ClaudeTailAfterXFastReturnDec4CoreV1.actual_word_f_return_at_V hmin
      hbmem hcmem hfmem hxmem hymem hb19 hcb hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hmLM hwbM hN hmMN
      hwyN hP hmNP hwcP hR hmPR hwfR hS hmRS hwcS hT hmST hxS hxT hV hmTV
      hwfV hW hmVW
  have hres' : (Fresh.Cascade.LonelyAt ds W ∧ 7/8≤W) ∨ ∃ r∈ds, InWay r W ∧
      IsMove ds W (nextOpening r W) ∧ r≠f ∧ r≠x ∧ r≠y ∧
      (InWay r V → 3*f≤r) := by
    rcases hres with hl | hst
    · exact Or.inl ⟨hl, le_of_not_gt (fun h =>
        N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hWlo h hl)⟩
    · exact Or.inr hst
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,hmoves,
    kf,mf,k,ny,hfc3,h1415,hWlo,hPV,hVW,hfS,hfTS,hfTc,hadvf,hrecf,hf23,h83,
    hfW,hfWV,hxV,hyP,hxWV,hyWP,hfWc,hxWc,hyWc,h1ret,hslow,hres'⟩

#print axioms actual_word_after_x_f_return_join

end N8Review.ClaudeTailAfterXFastReturnDec4JoinV1
