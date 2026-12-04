import ClaudeTailKFReturnDec4CoreV2
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailKFreshReaderRollingDec3V4

set_option maxHeartbeats 800000

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW1-K-F-SELECTED-C-RETURN), V2.
NOT compiled here; root owns the compiler. JoinV1 (never compiled) is preserved
unchanged; V2 imports and opens CoreV2 and uses the same small-helper style
(`linarith only`, explicit endpoints, plain `field_simp` only in the
own-opening gap helper).

Raw-prefix producer join for the c-active-at-L branch. Inputs: the raw
B/C/D/E/F/G/H/J prefix hypotheses used by the accepted
`TailKFreshReaderRollingDec3JoinV6` (the B construction hypotheses are not
needed; `¬InWay f C` is taken directly), the actual q = b move at J, both c
and f active at K, the actual K maximum selecting f, and c active at
L = nextOpening f K. Derived here by paid calls: 7f < 3c
(`actual_event_ratios`), 3x < b (`actual_bcf_history_b_return_forces_late_x`,
under the chosen tail state `NoFirstClear`, a hypothesis), 15x < 7f
(`actual_history_fresh_returns_separate_from_x`), and 1/8 < H < 91/228 by local
named travel E→F (b), F→G (c), G→H (b) from E < 1/3.
`tail_state_excludes_lonely` reads off that, under the same tail state, every
`LonelyAt` alternative of the core conclusion (all inside (1/8,7/8)) is
impossible.
-/

namespace N8Review.ClaudeTailKFReturnDec4JoinV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailKFreshReaderRollingDec3V4
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.ClaudeTailKFReturnDec4CoreV2

/-- A reader's own opening gap is less than a quarter of its period. -/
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
    linarith only [habs.1]

/-- A time gap from a reader's own-opening travel bound. -/
private theorem gap_time {s A B g : ℝ} (hs : 0<s) (hprod : s*(B-A)<1/4)
    (hslow : 1/4<g*s) : B-A<g := by
  by_contra h
  have h' : g≤B-A := le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_left h' hs.le
  linarith only [hm,hprod,hslow]

/-- Under the chosen tail state, no instant strictly inside (1/8,7/8) is
lonely. Used only to read the core conclusion; the core does not assume it. -/
theorem tail_state_excludes_lonely {ds : Finset ℝ} (hno : NoFirstClear ds)
    {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) : ¬Fresh.Cascade.LonelyAt ds P := by
  have hh := hno (8*P) (by linarith only [hlo]) (by linarith only [hhi])
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh

/-- The H window from the actual E→F→G→H openings. -/
theorem actual_H_window {b c E F G H : ℝ}
    (hb19 : 19<b) (hc19 : 19/3<c) (hElo : 1/8<E) (hEhi : E<1/3)
    (hwbE : InWay b E) (hF : F=nextOpening b E)
    (hwcF : InWay c F) (hG : G=nextOpening c F)
    (hwBG : InWay b G) (hH : H=nextOpening b G) :
    1/8<H ∧ H<91/228 := by
  have hb : 0<b := by linarith only [hb19]
  have hc : 0<c := by linarith only [hc19]
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwbE
  have hFG : F<G := by rw [hG]; exact lt_nextOpening hc hwcF
  have hGH : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
  have hbEF : b*(F-E)<1/4 := by rw [hF]; exact (opening_gap hb hwbE).2
  have hcFG : c*(G-F)<1/4 := by rw [hG]; exact (opening_gap hc hwcF).2
  have hbGH : b*(H-G)<1/4 := by rw [hH]; exact (opening_gap hb hwBG).2
  have hgEF : F-E<1/76 := gap_time hb hbEF (by linarith only [hb19])
  have hgFG : G-F<3/76 := gap_time hc hcFG (by linarith only [hc19])
  have hgGH : H-G<1/76 := gap_time hb hbGH (by linarith only [hb19])
  exact ⟨by linarith only [hElo,hEF,hFG,hGH],
    by linarith only [hEhi,hgEF,hgFG,hgGH]⟩

/-- Raw-prefix producer join: the accepted B…J prefix, the actual b move to
K, both fresh readers active at K, f selected, c active at L. Statement
identical to `ClaudeTailKFReturnDec4JoinV1` (with the CoreV2 continuation). -/
theorem actual_prefix_f_selected_c_active_L_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x B C D E F G H J K : ℝ}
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
    (hwcL : InWay c (nextOpening f K)) :
    7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧ 1/8<H ∧ H<91/228 ∧
    ∃ L M : ℝ, L=nextOpening f K ∧ M=nextOpening c L ∧ 3*f<c ∧
      1/8<L ∧ L<7/8 ∧ InWay c L ∧ ¬InWay f L ∧ ¬InWay x L ∧ ¬InWay 1 L ∧
      ¬InWay f M ∧
      ((∃ q∈ds, InWay q L ∧ IsMove ds L (nextOpening q L) ∧ M≤nextOpening q L ∧
          q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
       (∃ N : ℝ, N=nextOpening b L ∧ InWay b L ∧ IsMove ds L N ∧ M≤N ∧
          1/8<N ∧ N<7/8 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
            IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x)) ∨
       (IsMove ds L M ∧ 1/8<M ∧ M<7/8 ∧ ¬InWay c M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
          (Fresh.Cascade.LonelyAt ds M ∨
           (∃ q∈ds, InWay q M ∧ IsMove ds M (nextOpening q M) ∧
              q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
           (∃ N : ℝ, N=nextOpening b M ∧ InWay b M ∧ IsMove ds M N ∧
              1/8<N ∧ N<7/8 ∧
              ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
              (Fresh.Cascade.LonelyAt ds N ∨ ∃ r∈ds, InWay r N ∧
                IsMove ds N (nextOpening r N) ∧ r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x))))) := by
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
  have hHwin := actual_H_window hb19 hc19 hElo hEhi hwbE hF hwcF hG hwBG hH
  have hcore := f_selected_K_c_active_L_continues hmin
    hbmem hcmem hfmem hxmem hb19 hcb hratios.1 hfull.2.2.2 hlate.1
    hHwin.1 hHwin.2 hwxH hJ hwBJ hK hcK hfK hmKL hwcL
  exact ⟨hratios.1,hlate.1,hfull.2.2.2,hHwin.1,hHwin.2,hcore⟩

#print axioms opening_gap
#print axioms gap_time
#print axioms tail_state_excludes_lonely
#print axioms actual_H_window
#print axioms actual_prefix_f_selected_c_active_L_join

end N8Review.ClaudeTailKFReturnDec4JoinV2
