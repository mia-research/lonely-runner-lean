import ClaudeTailFreshYDec4CoreV1
import ClaudeTailKFReturnDec4JoinV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-FRESH-Y-HIGH). NOT compiled
here; root owns the compiler.

Raw-prefix producer join for the fresh-y high facet. Inputs: the raw B…J
prefix exactly as in the accepted `ClaudeTailKFReturnDec4JoinV2`, the actual
b move to K, c and f active at K, f selected, c active at L, M = nextOpening
c L with b active at M, N = nextOpening b M, y active and actually selected at
N, and b < 3y. The prefix ratios 7f < 3c, 3x < b, 15x < 7f and the H window
come from the same paid calls as JoinV2 (`actual_H_window` is JoinV2's public
theorem). `NoFirstClear` is the chosen conditional tail state (a hypothesis):
through JoinV2's `tail_state_excludes_lonely` it removes the lonely
alternative at P, which lies in (1/8,7/8). The conclusion is an actual new
selector outside {1,b,c,f,x,y}.
-/

namespace N8Review.ClaudeTailFreshYDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4

/-- Raw-prefix join: under the chosen tail state, the actual y opening P
selects an actual reader outside the six named readers. -/
theorem actual_prefix_fresh_y_three_join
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
    (hy3 : b<3*y) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
    ∃ P : ℝ, P=nextOpening y N ∧ IsMove ds N P ∧ 1/8<P ∧ P<7/8 ∧
      ¬InWay b P ∧ ¬InWay c P ∧ ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ¬InWay 1 P ∧
      ∃ r∈ds, InWay r P ∧ IsMove ds P (nextOpening r P) ∧
        r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x ∧ r≠y := by
  have hb1 := hmin b hbmem
  have hc1 := hmin c hcmem
  have hf1 := hmin f hfmem
  have hb : 0<b := by linarith only [hb1]
  have hc : 0<c := by linarith only [hc1]
  have hf : 0<f := by linarith only [hf1]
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
  obtain ⟨P,hP,hmNP,hPlo,hPhi,hbP,hcP,hfP,hxP,hyP,h1P,hres⟩ :=
    N8Review.ClaudeTailFreshYDec4CoreV1.fresh_y_three_facet hmin
      hbmem hcmem hfmem hxmem hb19 hcb hratios.1 hfull.2.2.2 hlate.1
      hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hL hwcL hM hwbM hN
      hwyN hmN hy3
  rcases hres with hl | hout
  · exact absurd hl
      (N8Review.ClaudeTailKFReturnDec4JoinV2.tail_state_excludes_lonely hno hPlo hPhi)
  · exact ⟨hratios.1,hlate.1,hfull.2.2.2,P,hP,hmNP,hPlo,hPhi,
      hbP,hcP,hfP,hxP,hyP,h1P,hout⟩

#print axioms actual_prefix_fresh_y_three_join

end N8Review.ClaudeTailFreshYDec4JoinV1
