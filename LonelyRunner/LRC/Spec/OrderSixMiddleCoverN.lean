import LonelyRunner.LRC.Spec.OrderSixMid_0_0N
import LonelyRunner.LRC.Spec.OrderSixMid_0_1N
import LonelyRunner.LRC.Spec.OrderSixMid_0_2N
import LonelyRunner.LRC.Spec.OrderSixMid_0_3N
import LonelyRunner.LRC.Spec.OrderSixMid_1_0N
import LonelyRunner.LRC.Spec.OrderSixMid_1_1N
import LonelyRunner.LRC.Spec.OrderSixMid_1_2N
import LonelyRunner.LRC.Spec.OrderSixMid_1_3N
import LonelyRunner.LRC.Spec.OrderSixMid_2_0N
import LonelyRunner.LRC.Spec.OrderSixMid_2_1N
import LonelyRunner.LRC.Spec.OrderSixMid_2_2N
import LonelyRunner.LRC.Spec.OrderSixMid_2_3N
import LonelyRunner.LRC.Spec.OrderSixMid_3_0N
import LonelyRunner.LRC.Spec.OrderSixMid_3_1N
import LonelyRunner.LRC.Spec.OrderSixMid_3_2N
import LonelyRunner.LRC.Spec.OrderSixMid_3_3N

/-!
# Order six `middle`: the box cover on offsets `c - b, d - b ∈ [0, 4]`, `b ≥ 1000`

Assembles the sixteen generated unit-square modules `OrderSixMid_i_kN` (generator
`experiments/n8/lower/order6/middle/order6_middle_emit_v1.py`, search `order6_middle_cover_v1.py`).
Every box applies `OrderSixMiddle.middle_box`; boxes the search left unresolved conclude `MidGap`.
-/

namespace LRC.SpecN.OrderSixMiddle

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual
  OrderSixLift OrderSixChain

/-- High speed, bounded offsets: lonely at some `R ∈ [1, 5)`, or the offsets lie in `MidGap`. -/
theorem middle_cover {b c d e : ℝ} (hb : (1000 : ℝ) ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hD4 : d - b ≤ 4) :
    (∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6)) ∨ MidGap (c - b) (d - b) := by
  have hp0 : (0 : ℝ) ≤ c - b := by linarith
  have hp1 : c - b ≤ 4 := by linarith
  have hD0 : (0 : ℝ) ≤ d - b := by linarith
  have hD1 : d - b ≤ 4 := hD4
  rcases le_total (c - b) 1 with sp0 | sp0
  · rcases le_total (d - b) 1 with sD0 | sD0
    · exact mid_0_0 hb hbc hcd hde hp0 sp0 hD0 sD0
    · rcases le_total (d - b) 2 with sD1 | sD1
      · exact mid_0_1 hb hbc hcd hde hp0 sp0 sD0 sD1
      · rcases le_total (d - b) 3 with sD2 | sD2
        · exact mid_0_2 hb hbc hcd hde hp0 sp0 sD1 sD2
        · exact mid_0_3 hb hbc hcd hde hp0 sp0 sD2 hD1
  · rcases le_total (c - b) 2 with sp1 | sp1
    · rcases le_total (d - b) 1 with sD0 | sD0
      · exact mid_1_0 hb hbc hcd hde sp0 sp1 hD0 sD0
      · rcases le_total (d - b) 2 with sD1 | sD1
        · exact mid_1_1 hb hbc hcd hde sp0 sp1 sD0 sD1
        · rcases le_total (d - b) 3 with sD2 | sD2
          · exact mid_1_2 hb hbc hcd hde sp0 sp1 sD1 sD2
          · exact mid_1_3 hb hbc hcd hde sp0 sp1 sD2 hD1
    · rcases le_total (c - b) 3 with sp2 | sp2
      · rcases le_total (d - b) 1 with sD0 | sD0
        · exact mid_2_0 hb hbc hcd hde sp1 sp2 hD0 sD0
        · rcases le_total (d - b) 2 with sD1 | sD1
          · exact mid_2_1 hb hbc hcd hde sp1 sp2 sD0 sD1
          · rcases le_total (d - b) 3 with sD2 | sD2
            · exact mid_2_2 hb hbc hcd hde sp1 sp2 sD1 sD2
            · exact mid_2_3 hb hbc hcd hde sp1 sp2 sD2 hD1
      · rcases le_total (d - b) 1 with sD0 | sD0
        · exact mid_3_0 hb hbc hcd hde sp2 hp1 hD0 sD0
        · rcases le_total (d - b) 2 with sD1 | sD1
          · exact mid_3_1 hb hbc hcd hde sp2 hp1 sD0 sD1
          · rcases le_total (d - b) 3 with sD2 | sD2
            · exact mid_3_2 hb hbc hcd hde sp2 hp1 sD1 sD2
            · exact mid_3_3 hb hbc hcd hde sp2 hp1 sD2 hD1

end LRC.SpecN.OrderSixMiddle
