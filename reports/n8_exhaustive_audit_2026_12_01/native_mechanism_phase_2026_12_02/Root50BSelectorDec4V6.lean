import Parent2529CascadeV3
import Parent2529PhasesV1

/-! Rules: 1, 7, 8, 13, 16, 18, 20, 22.
Report-only exact continuation at the named B opening for saved parent 50.
This proves an actual step can only be set by coordinates 1,4,5,6 (or B is
fixed); it does not assert that the start cascade reaches B. -/
namespace N8Review.Root50BSelectorDec4V6

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases

def Root50Domain (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧ 3 ≤ g 2 ∧ g 2 ≤ 4 ∧
  4 ≤ g 3 ∧ g 3 ≤ 5 ∧ 6 ≤ g 4 ∧ g 4 ≤ 7 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧ 25 ≤ g 6 ∧ g 6 ≤ 26 ∧ g 1 ≤ g 2

/-- At B=9/g2, the pinned reader, x2, and x3 are clear, including the
closed endpoints. -/
theorem B_clear_0_2_3 {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (i : Fin 7) (hi : i ≠ 1) (hi4 : i ≠ 4) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ) < g 2 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 2/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 2/8))
    apply ratio_clear hpos 1
    · norm_num
    · norm_num <;> nlinarith only [hpos]
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 2/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith
  · exact (hi4 rfl).elim
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

/-- Exact actual-step classification at B. If B is not fixed, the witnessed
maximum-opening reader is one of x1, x4, x5, x6. The disjunction is exhaustive
and preserves simultaneous blockers and tied maxima. -/
theorem B_actual_step_confined {g : Fin 7 → ℝ} (hp : Root50Domain g) :
    step (readings g) (9/g 2/8) = 9/g 2/8 ∨
      ∃ i : Fin 7,
        (i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6) ∧
        InWay (g i) (9/g 2/8) ∧
        step (readings g) (9/g 2/8) = nextOpening (g i) (9/g 2/8) := by
  have hm := isMove_step (readings g) (9/g 2/8)
  rcases hm with ⟨hclear,hfixed⟩ | ⟨d,hd,hway,htarget,hmax⟩
  · exact Or.inl hfixed
  · obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi] at hway htarget
    fin_cases i
    · exact ((not_lt_of_ge (B_clear_0_2_3 hp 0 (by decide) (by decide) (by decide) (by decide))) hway).elim
    · exact Or.inr ⟨1, Or.inl rfl, hway, by
        change step (readings g) (9/g 2/8) = nextOpening (g 1) (9/g 2/8) at htarget
        exact htarget⟩
    · exact ((not_lt_of_ge (B_clear_0_2_3 hp 2 (by decide) (by decide) (by decide) (by decide))) hway).elim
    · exact ((not_lt_of_ge (B_clear_0_2_3 hp 3 (by decide) (by decide) (by decide) (by decide))) hway).elim
    · exact Or.inr ⟨4, Or.inr (Or.inl rfl), hway, by
        change step (readings g) (9/g 2/8) = nextOpening (g 4) (9/g 2/8) at htarget
        exact htarget⟩
    · exact Or.inr ⟨5, Or.inr (Or.inr (Or.inl rfl)), hway, by
        change step (readings g) (9/g 2/8) = nextOpening (g 5) (9/g 2/8) at htarget
        exact htarget⟩
    · exact Or.inr ⟨6, Or.inr (Or.inr (Or.inr rfl)), hway, by
        change step (readings g) (9/g 2/8) = nextOpening (g 6) (9/g 2/8) at htarget
        exact htarget⟩

/-- At the preceding X opening, the B candidate is later than the fast
reader's Y=49/g6 opening throughout the saved closed parent. -/
theorem B_after_Y {g : Fin 7 → ℝ} (hp : Root50Domain g) :
    49/g 6 < 9/g 2 := by
  rcases hp with ⟨_,_,_,h2l,h2u,_,_,_,_,_,_,h6l,_,_⟩
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 2)]
  nlinarith

/-- Exact B/T ordering face, retaining the equality case as a tie. -/
theorem B_T_order_iff {g : Fin 7 → ℝ} (hp : Root50Domain g) :
    9/g 2 ≤ 17/g 5 ↔ 9*g 5 ≤ 17*g 2 := by
  rcases hp with ⟨_,_,_,h2l,_,_,_,_,_,h5l,_,_,_,_⟩
  rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 2) (by linarith : (0:ℝ)<g 5)]

#print axioms B_clear_0_2_3
#print axioms B_actual_step_confined
#print axioms B_after_Y
#print axioms B_T_order_iff

end N8Review.Root50BSelectorDec4V6
