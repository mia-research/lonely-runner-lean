import Root1EndpointSlowTransferV4
import ClaudeRoot1NextDec3SelectorV1
import ClaudeRoot1NextDec3ReachabilityV2
import Root1UClosureDec4V4

/-! Rules: 1, 6, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Two forced native clear points close the full normalized
Root1Domain. Under `ReachesX ∧ X5Band`, the actual branch faces force all
readers clear at 121/g6; under `ReachesX ∧ WBand`, they force all clear at
33/g5. Each point is proved directly by the native reader phases with exact
lap labels `[0,1,1,2,3,4,15]`; no trajectory is claimed to visit 121/g6.
The already-paid `exists_fixed_of_lonely` converter then turns either clear
point into `CascadeFixes` from 1/8. If neither band applies, paid Z-entry
no-slow bounds discharge the first two pruned Y-tail clauses and the accepted
Root1UClosure theorem handles the Z branch. Scope is the closed normalized
Root1Domain only; the physical subject/image join and other Root1 families
are outside this file.
-/
namespace N8Review.Root1NativeAnchorsDec4V5

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529CascadeChains
open N8Review.Parent2529Phases
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextReachability
open N8Review.Root1UClosureDec4V4
open N8Review.ClaudeRoot1NextAssemblyV2

/-- The X5 actual branch forces exactly the faces needed at 121/g6:
`121*g3≤23*g6`, `25*g6≤121*g4`, and `33*g6≤121*g5`. The E/direct route
is impossible; E/G and F are the two reachable mechanisms. -/
theorem x5_121_forcing_faces {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hX5 : X5Band g) :
    121*g 3 ≤ 23*g 6 ∧ 25*g 6 ≤ 121*g 4 ∧ 33*g 6 ≤ 121*g 5 := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  obtain ⟨h7,hAR,hroute⟩ := hR
  rcases hAR with hE | ⟨hF1,hF2,hF3⟩
  · rcases hroute with hA | hG
    · exfalso
      nlinarith [hX5.1,hE,hA.1,hA.2]
    · exact ⟨by nlinarith [hX5.1,hE,hG.1],
        by nlinarith [h7,hE,h6u],
        by nlinarith [hX5.1,hG.2.2]⟩
  · exact ⟨by nlinarith [hX5.1,hF1],
      by nlinarith [hF3],
      by nlinarith [hF2]⟩

/-- Exact native clearance at R=121/g6. The lap index for each coordinate is
0,1,1,2,3,4,15, respectively. All clear interval faces are included. -/
theorem x5_121_clear_all {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hX5 : X5Band g)
    (i : Fin 7) :
    (1/8:ℝ) ≤ distInt (g i*(121/g 6/8)) := by
  have hp0 := hp
  have hfaces := x5_121_forcing_faces hp0 hR hX5
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h6pos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(121/g 6/8))
    rw [h0]
    apply ratio_clear h6pos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(121/g 6/8))
    apply ratio_clear h6pos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(121/g 6/8))
    apply ratio_clear h6pos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(121/g 6/8))
    apply ratio_clear h6pos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(121/g 6/8))
    apply ratio_clear h6pos 3 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(121/g 6/8))
    apply ratio_clear h6pos 4 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(121/g 6/8))
    apply ratio_clear h6pos 15 <;> norm_num <;> linarith

/-- Positive readings for a Root1Domain. -/
theorem root1_readings_positive {g : Fin 7 → ℝ} (hp : Root1Domain g) :
    ∀ d ∈ readings g, 0 < d := by
  intro d hd
  obtain ⟨i,hi⟩ := reading_index_of_mem hd
  rw [← hi]
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  fin_cases i
  · change 0 < g 0; rw [h0]; norm_num
  · change 0 < g 1; linarith
  · change 0 < g 2; linarith
  · change 0 < g 3; linarith
  · change 0 < g 4; linarith
  · change 0 < g 5; linarith
  · change 0 < g 6; linarith

/-- The forced native X5 point gives the actual cascade from 1/8. -/
theorem x5_121_cascade_fixes {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hX5 : X5Band g) :
    CascadeFixes (readings g) (1/8) := by
  have hclear := x5_121_clear_all hp hR hX5
  have hpos := root1_readings_positive hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,h6u,_,_⟩
  have hRlo : (1:ℝ) ≤ 121/g 6 :=
    (le_div_iff₀ (by linarith : (0:ℝ)<g 6)).2 (by linarith)
  have htime : (1/8:ℝ) ≤ 121/g 6/8 :=
    div_le_div_of_nonneg_right hRlo (by norm_num : (0:ℝ) ≤ 8)
  have hlonely : LonelyAt (readings g) (121/g 6/8) := by
    intro d hd
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi]
    exact hclear i
  /- [PROVISIONAL: counting tool] The accepted native bridge from a positive
  start and a later lonely instant to an actual cascade fixed point uses only
  no-overshoot and the finite set of openings below that instant. -/
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely (ds := readings g)
    (t₀ := (1/8:ℝ)) (s := 121/g 6/8) hpos (by norm_num)
    hlonely htime
  exact ⟨cascadeSeq (readings g) (1/8), cascadeSeq_zero _ _,
    cascadeSeq_isMove _ _, N, hN⟩

/-- Under Root1Domain, ReachesX plus WBand forces E and the A-direct route.
The F/A-direct and any A/G alternatives contradict the exact W faces. -/
theorem w_forces_E_A_direct {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hW : WBand g) :
    7*g 5 < 9*g 4 ∧ 7*g 4 < 9*g 3 ∧ g 3 < g 4 := by
  have hp0 := hp
  obtain ⟨h7,hAR,hroute⟩ := hR
  have hnotG : ¬(39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3) := by
    intro hG
    nlinarith [hW.1,hG.2.2]
  have hA : 7*g 4 < 9*g 3 ∧ g 3 < g 4 := by
    rcases hroute with hA | hG
    · exact hA
    · exact (hnotG hG).elim
  rcases hAR with hE | ⟨hF1,hF2,hF3⟩
  · exact ⟨hE,hA.1,hA.2⟩
  · rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    exfalso
    nlinarith [hW.1,hF3,hA.1]

/-- Exact native clearance at R=33/g5. The lap indices are again
0,1,1,2,3,4,15, and the W/E/A-forced faces handle x3, x4, x5, x6. -/
theorem w_33_clear_all {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hW : WBand g)
    (i : Fin 7) :
    (1/8:ℝ) ≤ distInt (g i*(33/g 5/8)) := by
  have hp0 := hp
  have hEA := w_forces_E_A_direct hp0 hR hW
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h5pos : (0:ℝ)<g 5 := by linarith
  have h5fast : 2695*g 5 < 729*g 6 := by
    nlinarith [hEA.1,hEA.2.1,hW.1]
  have h3lo : 17*g 5 ≤ 33*g 3 := by
    nlinarith [hEA.1,hEA.2.1,hW.1]
  have h3hi : 33*g 3 ≤ 23*g 5 := by
    nlinarith [hW.1,h6u,h5l]
  have h4lo : 25*g 5 ≤ 33*g 4 := by nlinarith [hEA.1]
  have h4hi : 33*g 4 ≤ 31*g 5 := by nlinarith
  have h6lo : 121*g 5 ≤ 33*g 6 := by nlinarith [h5fast]
  have h6hi : 33*g 6 ≤ 127*g 5 := by nlinarith [h6u,h5l]
  have hslo : 9*g 5 ≤ 33*g 1 := by nlinarith [h5fast,h6u,h1l]
  have hslo2 : 9*g 5 ≤ 33*g 2 := by nlinarith [h5fast,h6u,h2l]
  have hshi : 33*g 2 ≤ 15*g 5 := by nlinarith [h2u,h5l]
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(33/g 5/8))
    apply ratio_clear h5pos 0 <;> norm_num <;> rw [h0] <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(33/g 5/8))
    apply ratio_clear h5pos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(33/g 5/8))
    apply ratio_clear h5pos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(33/g 5/8))
    apply ratio_clear h5pos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(33/g 5/8))
    apply ratio_clear h5pos 3 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(33/g 5/8))
    apply ratio_clear h5pos 4 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(33/g 5/8))
    apply ratio_clear h5pos 15 <;> norm_num <;> linarith

/-- The forced native W point gives the actual cascade from 1/8. -/
theorem w_33_cascade_fixes {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hW : WBand g) :
    CascadeFixes (readings g) (1/8) := by
  have hclear := w_33_clear_all hp hR hW
  have hpos := root1_readings_positive hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,h5l,h5u,_,_,_,_⟩
  have hRlo : (1:ℝ) ≤ 33/g 5 :=
    (le_div_iff₀ (by linarith : (0:ℝ)<g 5)).2 (by linarith)
  have htime : (1/8:ℝ) ≤ 33/g 5/8 :=
    div_le_div_of_nonneg_right hRlo (by norm_num : (0:ℝ) ≤ 8)
  have hlonely : LonelyAt (readings g) (33/g 5/8) := by
    intro d hd
    obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi]
    exact hclear i
  /- [PROVISIONAL: counting tool] The accepted native bridge from a positive
  start and a later lonely instant to an actual cascade fixed point uses only
  no-overshoot and the finite set of openings below that instant. -/
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely (ds := readings g)
    (t₀ := (1/8:ℝ)) (s := 33/g 5/8) hpos (by norm_num)
    hlonely htime
  exact ⟨cascadeSeq (readings g) (1/8), cascadeSeq_zero _ _,
    cascadeSeq_isMove _ _, N, hN⟩

/-- Whole closed normalized Root1Domain assembly. If neither anchor band
occurs, the paid X selector leaves only Z; its no-slow lemma makes the first
two NoU tail clauses vacuous, and accepted Root1UClosure closes that branch. -/
theorem root1_closed_domain_cascade_fixes {g : Fin 7 → ℝ}
    (hp : Root1Domain g) : CascadeFixes (readings g) (1/8) := by
  by_cases hR : ReachesX g
  · by_cases hX5 : X5Band g
    · exact x5_121_cascade_fixes hp hR hX5
    · by_cases hW : WBand g
      · exact w_33_cascade_fixes hp hR hW
      · by_cases hX : XClear g
        · exact root1_cascade_fixes hp (fun _ => hX)
        · have hZ : ZBand g := by
            by_contra hnotZ
            exact hX ⟨hX5,hnotZ,hW⟩
          have hYNoU : YEntry g → YTailNoU g := by
            intro hY
            rcases hY with ⟨h5,_⟩ | ⟨_,hZentry,hz⟩ | ⟨hWentry,_,_⟩
            · exact (hX5 h5).elim
            · have h1u : g 1 ≤ 3 := by rcases hp with ⟨_,_,h1u,_,_,_,_,_,_,_,_,_,_,_,_⟩; exact h1u
              have h2u : g 2 ≤ 3 := by rcases hp with ⟨_,_,_,_,h2u,_,_,_,_,_,_,_,_,_,_⟩; exact h2u
              have h1no := rn_Z_entry_no_slow hp hz h1u
              have h2no := rn_Z_entry_no_slow hp hz h2u
              exact ⟨fun hs1 => (not_lt_of_ge h1no hs1).elim,
                fun _ hs2 => (not_lt_of_ge h2no hs2).elim⟩
            · exfalso
              have hg3 : (0:ℝ) < g 3 := by
                rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,_,_,_,_,_⟩
                linarith
              nlinarith [hZ.2,hWentry.1]
          exact root1_cascade_fixes_ext_noU hp (fun _ _ hY => hYNoU hY)
  · exact root1_cascade_fixes hp (fun hR' => (hR hR').elim)

#print axioms x5_121_forcing_faces
#print axioms x5_121_clear_all
#print axioms root1_readings_positive
#print axioms x5_121_cascade_fixes
#print axioms w_forces_E_A_direct
#print axioms w_33_clear_all
#print axioms w_33_cascade_fixes
#print axioms root1_closed_domain_cascade_fixes
end N8Review.Root1NativeAnchorsDec4V5
