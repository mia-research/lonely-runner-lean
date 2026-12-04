import Fresh.TailStrip49Cover
import Lean

namespace Fresh.TailStrip49

set_option maxHeartbeats 0 in
/-- Closed arithmetic replay for the two-window width bound with slow cap 17. -/
theorem smallSlowWidthCheck :
    (List.range' 1 26).all (checkFirstWith (cappedWidthCover 17 25)) = true := by
  native_decide

/-- [PROVISIONAL: covering] Slow cap 17 suffices for every fastest rate
at or above 50, with no upper bound on that rate. -/
theorem bandClearPoint_of_slow_cap17 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hslow : g 5 ≤ 17) (hfast : 50 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g :=
  bandClearPoint_of_capped_width_check smallSlowWidthCheck (by decide) pin ordered
    (hslow.trans (by norm_num)) (by exact_mod_cast hslow) (by norm_num; exact hfast)

set_option maxHeartbeats 0 in
theorem slowCap51WidthCheck :
    (List.range' 1 26).all (checkFirstWith (cappedWidthCover 51 64)) = true := by
  native_decide

/-- [PROVISIONAL: covering] With the second-fastest reading capped at 51, the last reading can be
absorbed at every rate at or above 128. -/
theorem bandClearPoint_of_slow_cap51 {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hslow : g 5 ≤ 51) (hfast : 128 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g :=
  bandClearPoint_of_capped_width_check slowCap51WidthCheck (by decide) pin ordered
    hslow (by exact_mod_cast hslow) (by norm_num; exact hfast)

#print axioms bandClearPoint_of_slow_cap51

#print axioms bandClearPoint_of_slow_cap17

/-- [PROVISIONAL: covering] Above 51, only tuples with a second-fastest reading
above 17 still require a separate landing argument. -/
theorem bandClearPoint_above51_of_large_slow
    (largeSlow : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 51 < g 6 → 17 < g 5 →
      Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 51 < g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  by_cases small : g 5 ≤ 17
  · exact bandClearPoint_of_slow_cap17 pin ordered small (by linarith)
  · exact largeSlow g pin ordered fast (lt_of_not_ge small)

#print axioms bandClearPoint_above51_of_large_slow

end Fresh.TailStrip49
