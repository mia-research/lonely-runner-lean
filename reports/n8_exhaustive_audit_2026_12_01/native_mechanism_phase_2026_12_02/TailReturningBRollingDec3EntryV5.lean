import TailReturningBRollingDec3EntryCoreV1
import TailFreshAtEGapRatioDec3V3

set_option maxHeartbeats 800000

/-! Prefix adapter: derive the slow-reader ratios from the paid actual
B→C→D→E→F event history, apply the accepted outsider-entry result to obtain
the actual J selector, and continue its q=b face through K. -/
namespace N8Review.TailReturningBRollingDec3EntryV5
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryCoreV1

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

/-- Actual B/C/D/E/F/G/H/J history, including the paid return-profile
conditions on f-at-C and c-at-E. It returns the actual J selector q. If that
actual selector is b, the theorem continues it through its own K opening.
The K profile records exact c/f fresh-entry faces rather than assuming a
cleared core. -/
theorem actual_prefix_qb_resolves_at_K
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
    (hwcF : InWay c F) (hfreshC : ¬InWay f (nextOpening c (nextOpening b (1/8))))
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
          ((¬InWay c K ∧ ¬InWay f K) →
            r≠1 ∧ r≠b ∧ r≠x ∧ r≠c ∧ r≠f)) := by
  subst B
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hfreshC' : ¬InWay f C := by simpa only [hC] using hfreshC
  have hratio := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
    hwbE hF hwcF hcb hfreshC' hclearcE
  have hentry := actual_bcf_history_b_return_forces_late_x hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hElo hEhi
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ
  rcases hentry with ⟨hxslow,_,_,_,_,hqentry⟩
  rcases hqentry with ⟨q,hq,hqx,hq1,hwq,hmq,hqmax⟩
  have hmain : q=b → ∃ K : ℝ, K=nextOpening b J ∧
      1/8<K ∧ K<7/8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
        (¬InWay c K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧ |c*K-(n:ℝ)|<1/8) ∧
        (¬InWay f K ∨ ∃ n : ℤ,
          (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧ |f*K-(n:ℝ)|<1/8) ∧
        ∃ r∈ds, InWay r K ∧ IsMove ds K (nextOpening r K) ∧
          ((¬InWay c K ∧ ¬InWay f K) →
            r≠1 ∧ r≠b ∧ r≠x ∧ r≠c ∧ r≠f) := by
    intro hqb
    subst q
    let K := nextOpening b J
    have hmove : IsMove ds J K := by simpa [K] using hmq
    have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwbE
    have hFG : F<G := by rw [hG]; exact lt_nextOpening hc hwcF
    have hGH : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
    have hEH : E<H := hEF.trans (hFG.trans hGH)
    have hHlo : 1/8<H := hElo.trans hEH
    have hGapBE := opening_gap hb hwbE
    have hGapCF := opening_gap hc hwcF
    have hGapBG := opening_gap hb hwBG
    have hBEprod : b*(F-E)<1/4 := by rw [hF]; exact hGapBE.2
    have hCFprod : c*(G-F)<1/4 := by rw [hG]; exact hGapCF.2
    have hBGprod : b*(H-G)<1/4 := by rw [hH]; exact hGapBG.2
    have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
    have hsmallC : (1/4:ℝ)/c<3/76 := (div_lt_iff₀ hc).2 (by nlinarith [hc19])
    have hFgap : F-E<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBEprod)
    have hGgap : G-F<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hCFprod)
    have hHgap : H-G<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hBGprod)
    have htotal : H-E=(F-E)+(G-F)+(H-G) := by ring
    have hbound : H-E<1/19+1/76 := by rw [htotal]; linarith [lt_trans hFgap hsmallB,lt_trans hGgap hsmallC,lt_trans hHgap hsmallB]
    have hHhi : H<91/228 := by
      have heq : (1:ℝ)/3+1/19+1/76=91/228 := by norm_num
      linarith [hEhi,hbound,heq]
    have hpost := actual_b_selector_at_J_continues_to_K hno hmin
      hbmem hcmem hfmem hxmem hb19 hcb hratio.1 hxslow hwxH hJ
      hHlo hHhi hwBJ (K:=K) rfl hmove
    rcases hpost with ⟨hKlo,hKhi,hbclear,hxclear,h1clear,hcProfile,hfProfile,hnext⟩
    exact ⟨K,rfl,hKlo,hKhi,hbclear,hxclear,h1clear,hcProfile,hfProfile,hnext⟩
  exact ⟨q,hq,hqx,hq1,hwq,hmq,hqmax,hmain⟩

#print axioms opening_gap
#print axioms actual_prefix_qb_resolves_at_K
end N8Review.TailReturningBRollingDec3EntryV5
