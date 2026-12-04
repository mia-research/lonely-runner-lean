import Fresh.CappedTailCriterion
import Fresh.TailPrefix112
import Fresh.TailFivePrefix108Replay
import Fresh.StrictPrefixReplacement

namespace Fresh.FiniteRelations

open Set

/-- The existing five- and six-reading width checks overlap: above 112
the extra reading cannot cover the interior of the five-reading cell. -/
theorem strictFifthCappedPrefix_of_width {cap den depth : ℕ}
    (hden : 0 < den) (hd : 2*(den : ℝ) ≤ 112)
    (checked : Fresh.TailStrip49.checkFivePrefix cap den depth = true) :
    StrictFifthCappedPrefix cap := by
  intro r lower ordered capBound
  by_cases slow : r 4 ≤ 112
  · exact strictSixPrefix112 r
      (fun i => lower.trans (ordered (Fin.zero_le i)))
      (fun i => (ordered (Fin.le_last i)).trans slow)
  have fast : 112 < r 4 := lt_of_not_ge slow
  let g : Fin 7 → ℝ := ![1,r 0,r 1,r 2,r 3,r 4,r 4]
  have hg : Monotone g := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact lower
    · exact ordered (by decide : (0 : Fin 5) ≤ 1)
    · exact ordered (by decide : (1 : Fin 5) ≤ 2)
    · exact ordered (by decide : (2 : Fin 5) ≤ 3)
    · exact ordered (by decide : (3 : Fin 5) ≤ 4)
    · exact le_rfl
  obtain ⟨L,U,window,width,retained⟩ := retainedCell_of_fivePrefix_check
    (g := g) hden checked rfl hg capBound
  have hpos : 0 < r 4 := by linarith
  have product : 1/4 < r 4*(U/8-L/8) := by
    have dp : (0 : ℝ) < den := by exact_mod_cast hden
    have gap : (2 : ℝ) < r 4/den := (lt_div_iff₀ dp).mpr (hd.trans_lt fast)
    have hstep := mul_le_mul_of_nonneg_left width hpos.le
    rw [show r 4*(1/(den:ℝ)) = r 4/den by ring] at hstep
    linarith only [hstep,gap,show r 4*(U/8-L/8) = (r 4*(U-L))/8 by ring]
  obtain ⟨t,ht,hclear⟩ := strict_replacement_of_width hpos product
  have lowerT : L < 8*t := by linarith [ht.1]
  have upperT : 8*t < U := by linarith [ht.2]
  refine ⟨t, ?_, fun i => ?_⟩
  · rcases window.2.2.2 with h | h
    · exact Or.inl ⟨by linarith [window.1],by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith [window.2.2.1]⟩
  have interior (j : Fin 7) (hj : j.val < 5) (hp : 0 < g j) :
      (1/8 : ℝ) < distInt (g j*t) := by
    let e := min (8*t-L) (U-8*t)
    have ep : 0 < e := lt_min (by linarith) (by linarith)
    have hsub : Icc (8*t-e) (8*t+e) ⊆ Icc L U := by
      intro s hs
      exact ⟨by linarith [hs.1,min_le_left (8*t-L) (U-8*t)],
        by linarith [hs.2,min_le_right (8*t-L) (U-8*t)]⟩
    have h := strict_of_interior_cell hp (show 8*t-e < 8*t+e by linarith)
      (fun R hR => retained j hj R (hsub hR))
    rw [show (8*t-e+(8*t+e))/2/8 = t by ring] at h
    exact h
  fin_cases i
  · exact interior 1 (by decide) (zero_lt_one.trans_le lower)
  · exact interior 2 (by decide) (zero_lt_one.trans_le (lower.trans (ordered (by decide : (0 : Fin 5) ≤ 1))))
  · exact interior 3 (by decide) (zero_lt_one.trans_le (lower.trans (ordered (by decide : (0 : Fin 5) ≤ 2))))
  · exact interior 4 (by decide) (zero_lt_one.trans_le (lower.trans (ordered (by decide : (0 : Fin 5) ≤ 3))))
  · exact hclear

theorem strictFifthCappedPrefix96 : StrictFifthCappedPrefix 96 :=
  strictFifthCappedPrefix_of_width (by decide) (by norm_num)
    Fresh.TailStrip49.fivePrefix96Checked

theorem strictFifthCappedPrefix108 : StrictFifthCappedPrefix 108 :=
  strictFifthCappedPrefix_of_width (by decide) (by norm_num)
    Fresh.TailStrip49.fivePrefix108Checked

/-- A quantitative cutoff for the enlarged capped branch. -/
theorem bandClearPoint_of_fifth_cap108 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (cap : g 4 ≤ 108)
    (fast : 12320 ≤ g 6) : Fresh.BandNoCarve.BandClearPoint g := by
  by_cases slow : g 5 ≤ 112
  · exact bandClearPoint_of_slow_cap112 pin ordered slow (by linarith)
  have h₅ := lt_of_not_ge slow
  obtain ⟨L,U,window,width,retained⟩ := retainedCell_of_fivePrefix_check
    (by decide) Fresh.TailStrip49.fivePrefix108Checked pin ordered cap
  apply Fresh.TailStrip49.bandClearPoint_of_twoFast_delay ordered
    (by linarith : 0 < g 5) window _ retained
  have d₅ : 2/g 5 ≤ (2/112 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 5)).mpr (by nlinarith only [h₅])
  have d₆ : 4/g 6 ≤ (4/12320 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < g 6)).mpr (by nlinarith only [fast])
  norm_num at width ⊢
  linarith

#print axioms bandClearPoint_of_fifth_cap108
#print axioms strictFifthCappedPrefix108

end Fresh.FiniteRelations
