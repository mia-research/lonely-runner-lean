import Root1USlowV2RollingDec4V13
import ClaudeRoot1NextDec3LandingV2
import ClaudeRoot1UEntryDec4TerminalV2
import ClaudeRoot1UFreshDec4LandingV1
import ClaudeRoot1HistoryPruneDec3ComposeV2
import ClaudeRoot1X4FreshRollingDec3ComposeV2
import ClaudeRoot1RollingDec3ComposeV3

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Actual Y-tail composition under the paid pruned
HistoryPrune premise. The old unconditional UClear tail clause is removed:
when the actual U-active/slow2-active antecedent holds, the native Y→U branch
is proved through fixed U, active-x1 terminal V1, or active-x2 V2 with its
fresh x1 landing; otherwise the pruned P clause is vacuous and is converted
through the already-paid P→F→N consumer chain. This remains conditional on the
first two Y-tail consumer clauses and is not a global Root1 closure claim.
-/
namespace N8Review.Root1UClosureDec4V4

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529CascadeChains
open N8Review.Parent2529Phases
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLandingV2 N8Review.ClaudeRoot1NextTailV2
open N8Review.ClaudeRoot1NextAssemblyV2 N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingCompose
open N8Review.ClaudeRoot1UEntry N8Review.ClaudeRoot1UEntryTerminal
open N8Review.ClaudeRoot1UFreshLanding
open N8Review.ClaudeRoot1HistoryPrune
open N8Review.ClaudeRoot1HistoryPruneCompose
open N8Review.ClaudeRoot1X4FreshCompose
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.Root1USlowV2RollingDec4V13
open N8Review.Root1USlowV2RollingDec4V5
open N8Review.Root1Cell0RollingDec3V2

/-- The paid P-tail obligations before the U clause. -/
def YTailNoU (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → V2TailOKP g)

/-- Whole actual U branch from Y. The x1-active-at-U case uses the paid
actual terminal V1 theorem. If x1 is clear, x2 either clears at U (fixed)
or forces U→V2; there x1 either clears or is the sole blocker, and its fresh
landing is paid by `uf_V2_fixes_of_move`. -/
theorem actual_U_branch_fixes_from_Y {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (hU : 63*g 5 < 17*g 6) :
    CascadeFixes (readings g) (17/g 5/8) := by
  have h53 := y_core_clear_from_actual_entry hp hEntry
  have h1Y : 17*g 1 ≤ 7*g 5 := by
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    linarith
  have hmYU := rn_Y_move_to_U hp h53 h1Y h2Y hU
  by_cases hslow1 : 7*g 6 < 65*g 1
  · exact ue_Y_fixes_U_V1 hp hR hEntry h2Y hU hslow1
  · have h1clear : 65*g 1 ≤ 7*g 6 := le_of_not_gt hslow1
    have h4U := actual_Y_entry_U_x4_clear hR hEntry hU
    by_cases h2clear : 65*g 2 ≤ 7*g 6
    · have hUC : UClear g := ⟨h2clear,h4U⟩
      have hfixU := rn_U_step_fixed hp hUC
      exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 17/g 5) (T := 65/g 6) hmYU)
        (fixes_after_zero_moves hfixU)
    · have h2active : 7*g 6 < 65*g 2 := lt_of_not_ge h2clear
      have h12strict : g 1 < g 2 := by nlinarith
      have hV13 := actual_U_V2_then_fixed_or_x1 hp hR hEntry h2Y hU h1clear h2active
      rcases hV13 with ⟨hmU, hV2choice⟩
      have hE : 7*g 5 < 9*g 4 := (ue_U_entry hp hR hEntry hU).2.2.2
      have hrest := V2_clear_except_x1 hp hR hEntry h2Y hU hE h2active
      have hphase := V2_x1_clear_or_phase hp
      by_cases hB1lo : 7*g 2 < 9*g 1
      · have hB1 : 7*g 2 < 9*g 1 ∧ g 1 < g 2 := ⟨hB1lo,h12strict⟩
        have hway : InWay (g 1) (9/g 2/8) := by
          rcases hphase with ⟨hno, hclear⟩ | ⟨_, _, hw, _⟩
          · exact (hno ⟨hB1lo, by nlinarith [h12strict]⟩).elim
          · exact hw
        have hopen : nextOpening (g 1) (9/g 2/8) = 9/g 1/8 := by
          rcases hphase with ⟨hno, hclear⟩ | ⟨_, _, _, hopen⟩
          · exact (hno ⟨hB1lo, by nlinarith [h12strict]⟩).elim
          · exact hopen
        have hmV2 : IsMove (readings g) (9/g 2/8) (9/g 1/8) := by
          apply parent_move_of_unique_blocker (R := 9/g 2) (T := 9/g 1) 1 hway ?_ hopen
          intro d hd hw
          obtain ⟨i, hi⟩ := reading_index_of_mem hd
          by_cases hi1 : i = 1
          · subst i
            exact hi.symm
          · rw [← hi] at hw
            exact ((not_lt_of_ge (hrest i hi1)) hw).elim
        have hCFV2 := uf_V2_fixes_of_move hp hR hEntry hU h2Y h2active h1clear hB1 hmV2
        exact rn_fixes_of_step
          (parent_step_eq_of_move (R := 17/g 5) (T := 65/g 6) hmYU)
          (rn_fixes_of_step (parent_step_eq_of_move (R := 65/g 6) (T := 9/g 2) hmU) hCFV2)
      · have hclear1 : (1/8:ℝ) ≤ distInt (g 1*(9/g 2/8)) := by
          rcases hphase with ⟨_, hclear⟩ | ⟨hband, _, _, _⟩
          · exact hclear
          · exact (hB1lo hband).elim
        have hfixV2 : step (readings g) (9/g 2/8) = 9/g 2/8 := by
          apply parent_step_eq_of_clear (R := 9/g 2)
          intro i
          by_cases hi1 : i = 1
          · subst i
            exact not_lt_of_ge hclear1
          · exact not_lt_of_ge (hrest i hi1)
        exact rn_fixes_of_step
          (parent_step_eq_of_move (R := 17/g 5) (T := 65/g 6) hmYU)
          (rn_fixes_of_step (parent_step_eq_of_move (R := 65/g 6) (T := 9/g 2) hmU)
            (fixes_after_zero_moves hfixV2))

/-- From the first two paid tail clauses, the Y cascade fixes. When the
actual U antecedent is false, construct the already-paid pruned P tail and
reuse its P→F→N path; when it is true, use the explicit actual U cascade. -/
theorem fixes_from_Y_tail_noU {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h53 : 9*g 5 ≤ 17*g 3) (hT : YTailNoU g) :
    CascadeFixes (readings g) (17/g 5/8) := by
  obtain ⟨h1tail,h2tail⟩ := hT
  by_cases hUcase : 17*g 2 ≤ 7*g 5 ∧ 63*g 5 < 17*g 6
  · exact actual_U_branch_fixes_from_Y hp hR hEntry hUcase.1 hUcase.2
  · have hP : YTailOKP g := by
      refine ⟨h1tail,h2tail,?_⟩
      intro h2Y hU
      exact (hUcase ⟨h2Y,hU⟩).elim
    have hF : YTailOKF g := hp_tailF_of_P hp hR hP
    have hN : YTailOKN g := rf_tailN_of_F hp hEntry hF
    exact rv_fixes_from_Y hp hEntry h53 hN

/-- The actual selector at X, with the new Y-tail consumer. This is only the
conditional Root1 mechanism family; all selected moves are native steps. -/
theorem fixes_from_X_tail_noU {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g)
    (hY : YEntry g → YTailNoU g) :
    CascadeFixes (readings g) (9/g 3/8) := by
  rcases rn_X_selector hp hnX with ⟨h5,hW,hs⟩ | ⟨h5,hZ,hs⟩ | ⟨hWb,h5,hs⟩
  · have hE : YEntry g := Or.inl ⟨h5,hW⟩
    have h53 := y_core_clear_from_actual_entry hp hE
    exact rn_fixes_of_step hs (fixes_from_Y_tail_noU hp hR hE h53 (hY hE))
  · by_cases hz5 : 15*g 6 < 49*g 5
    · have hE : YEntry g := Or.inr (Or.inl ⟨h5,hZ,hz5⟩)
      have h53 := y_core_clear_from_actual_entry hp hE
      exact rn_fixes_of_step hs
        (rn_fixes_of_step (parent_step_eq_of_move (R := 49/g 6) (T := 17/g 5)
          (rn_Z_move_to_Y hp hZ hz5))
          (fixes_from_Y_tail_noU hp hR hE h53 (hY hE)))
    · exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_Z_step_fixed hp hZ (le_of_not_gt hz5)))
  · by_cases hw5 : 57*g 5 < 17*g 6
    · have hE : YEntry g := Or.inr (Or.inr ⟨hWb,h5,hw5⟩)
      have h53 := y_core_clear_from_actual_entry hp hE
      exact rn_fixes_of_step hs
        (rn_fixes_of_step (parent_step_eq_of_move (R := 57/g 6) (T := 17/g 5)
          (rn_W_move_to_Y hp hWb.2.le hw5))
          (fixes_from_Y_tail_noU hp hR hE h53 (hY hE)))
    · have h3 : 9*g 6 ≤ 57*g 3 := hWb.2.le
      exact rn_fixes_of_step hs
        (fixes_after_zero_moves (rn_W_step_fixed hp h3 (le_of_not_gt hw5)))

/-- Root1 conditional assembly with the actual U clause discharged. The
remaining assumptions are exactly the first two consumer clauses of the
pruned HistoryPrune P package. -/
theorem root1_cascade_fixes_ext_noU {g : Fin 7 → ℝ}
    (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailNoU g) :
    CascadeFixes (readings g) (1/8) := by
  by_cases hR : ReachesX g
  · by_cases hX : XClear g
    · exact root1_cascade_fixes hp (fun _ => hX)
    · exact rn_prefix_to_X hp hR (fixes_from_X_tail_noU hp hR hX (h hR hX))
  · exact root1_cascade_fixes hp (fun hR' => (hR hR').elim)

#print axioms actual_U_branch_fixes_from_Y
#print axioms fixes_from_Y_tail_noU
#print axioms fixes_from_X_tail_noU
#print axioms root1_cascade_fixes_ext_noU
end N8Review.Root1UClosureDec4V4
