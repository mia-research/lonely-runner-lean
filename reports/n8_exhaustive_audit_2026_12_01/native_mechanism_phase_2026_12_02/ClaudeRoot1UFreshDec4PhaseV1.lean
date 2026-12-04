import ClaudeRoot1UEntryDec4V1

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Actual context for the landing after the fresh x1 return:
Y → U = 65/g6 → V2 = 9/g2 → 9/g1. Hypotheses, all actual:
  Root1Domain, ReachesX, YEntry, U active (63g5 < 17g6), x2 clear at Y
  (17g2 ≤ 7g5), x2 active at U (7g6 < 65g2), x1 clear at U (65g1 ≤ 7g6),
  fresh x1 at V2 (B1: 7g2 < 9g1 ∧ g1 < g2).
The W band, A-direct route and E guard come from the [L] `ue_U_entry`.
The band worker owns U → V2 and the V2 selector; NOT duplicated here.

At 9/g1 (reading 9gi/g1):
  * x0, x1, x2, x4 clear (`uf_V1_core`).
  * x3 in way only in (15,17): opening 17/g3 (`uf_V1_x3_inway`).
  * x5 in way only in (23,25): opening 25/g5 (`uf_V1_x5_inway`).
  * x6 in way only in (87,89), (95,97) or (103,105): openings 89/g6, 97/g6,
    105/g6 (`uf_V1_x6_inway`).
  * x6 in (87,89) forces x5 in way; x6 in (95,97) forces x3 in way
    (`uf_x6a_forces_x5`, `uf_x6b_forces_x3`).
Closed faces are clear throughout; ties are non-strict.
-/

namespace N8Review.ClaudeRoot1UFresh

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.ClaudeRoot1UEntry

/-- The actual facts used at and after the fresh landing. -/
def UFCtx (g : Fin 7 → ℝ) : Prop :=
  7 < g 5 ∧ 7*g 5 < 9*g 4 ∧ 7*g 4 < 9*g 3 ∧ g 3 < g 4 ∧
  55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3 ∧ 63*g 5 < 17*g 6 ∧
  17*g 2 ≤ 7*g 5 ∧ 7*g 6 < 65*g 2 ∧ 65*g 1 ≤ 7*g 6 ∧
  7*g 2 < 9*g 1 ∧ g 1 < g 2

/-- The context is derived from the actual history, not assumed. -/
theorem uf_ctx {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (hU : 63*g 5 < 17*g 6) (h2Y : 17*g 2 ≤ 7*g 5)
    (h2U : 7*g 6 < 65*g 2) (h1U : 65*g 1 ≤ 7*g 6)
    (hB1 : 7*g 2 < 9*g 1 ∧ g 1 < g 2) : UFCtx g := by
  obtain ⟨hW, _, hAd, hEg⟩ := ue_U_entry hp hR hE hU
  have w1 : 55*g 3 < 9*g 6 := hW.1
  have w2 : 9*g 6 < 57*g 3 := hW.2
  exact ⟨hR.1, hEg, hAd.1, hAd.2, w1, w2, hU, h2Y, h2U, h1U, hB1.1, hB1.2⟩

/-- Derived: 49g5 < 81g3 (E, A), 49g6 < 585g1 (U, B1),
17g6 < 105g3 (105·343 = 36015 > 35802 = 17·26·81), 25g3 < 17g5. -/
theorem uf_derived {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g) :
    49*g 5 < 81*g 3 ∧ 49*g 6 < 585*g 1 ∧ 17*g 6 < 105*g 3 ∧
    25*g 3 < 17*g 5 := by
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have d1 : 49*g 5 < 81*g 3 := by linarith
  have d2 : 49*g 6 < 585*g 1 := by linarith
  exact ⟨d1, d2, by linarith, by linarith⟩

/-- x0, x1, x2, x4 are clear at 9/g1. -/
theorem uf_V1_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (i : Fin 7) (hi3 : i ≠ 3) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 1/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 1/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 1/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

/-- x3 at 9/g1: reading in [9, 23]; in way only in (15,17), opening 17/g3. -/
theorem uf_V1_x3_inway {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (hw : InWay (g 3) (9/g 1/8)) :
    15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1 ∧
    nextOpening (g 3) (9/g 1/8) = 17/g 3/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have hlo : 9*g 1 ≤ 9*g 3 := by linarith
  have hhi : 9*g 3 ≤ 23*g 1 := by linarith
  by_cases a : 9*g 3 ≤ 15*g 1
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8)) := by
      apply ratio_clear hq 1 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · by_cases b : 17*g 1 ≤ 9*g 3
    · exfalso
      have hcl : (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8)) := by
        apply ratio_clear hq 2 <;> norm_num <;> linarith
      exact (not_lt_of_ge hcl) hw
    · have a' : 15*g 1 < 9*g 3 := lt_of_not_ge a
      have b' : 9*g 3 < 17*g 1 := lt_of_not_ge b
      have hz := ratio_phase (d := g 3) (C := 9) (q := g 1) hq 2
        (by norm_num; linarith) (by norm_num; linarith)
      refine ⟨a', b', ?_⟩
      calc nextOpening (g 3) (9/g 1/8) = (((2:ℤ):ℝ)+1/8)/g 3 := hz.2
           _ = 17/g 3/8 := by ring

/-- x5 at 9/g1: reading in [17, 31]; in way only in (23,25), opening 25/g5. -/
theorem uf_V1_x5_inway {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (hw : InWay (g 5) (9/g 1/8)) :
    23*g 1 < 9*g 5 ∧ 9*g 5 < 25*g 1 ∧
    nextOpening (g 5) (9/g 1/8) = 25/g 5/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have hlo : 17*g 1 ≤ 9*g 5 := by linarith
  have hhi : 9*g 5 ≤ 31*g 1 := by linarith
  by_cases a : 9*g 5 ≤ 23*g 1
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8)) := by
      apply ratio_clear hq 2 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · by_cases b : 25*g 1 ≤ 9*g 5
    · exfalso
      have hcl : (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8)) := by
        apply ratio_clear hq 3 <;> norm_num <;> linarith
      exact (not_lt_of_ge hcl) hw
    · have a' : 23*g 1 < 9*g 5 := lt_of_not_ge a
      have b' : 9*g 5 < 25*g 1 := lt_of_not_ge b
      have hz := ratio_phase (d := g 5) (C := 9) (q := g 1) hq 3
        (by norm_num; linarith) (by norm_num; linarith)
      refine ⟨a', b', ?_⟩
      calc nextOpening (g 5) (9/g 1/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hz.2
           _ = 25/g 5/8 := by ring

/-- x6 at 9/g1: reading in [81, 111]; in way only in laps 11, 12, 13. -/
theorem uf_V1_x6_inway {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (hw : InWay (g 6) (9/g 1/8)) :
    (87*g 1 < 9*g 6 ∧ 9*g 6 < 89*g 1 ∧
      nextOpening (g 6) (9/g 1/8) = 89/g 6/8) ∨
    (95*g 1 < 9*g 6 ∧ 9*g 6 < 97*g 1 ∧
      nextOpening (g 6) (9/g 1/8) = 97/g 6/8) ∨
    (103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1 ∧
      nextOpening (g 6) (9/g 1/8) = 105/g 6/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have hlo : 81*g 1 ≤ 9*g 6 := by linarith
  have hhi : 9*g 6 ≤ 111*g 1 := by linarith
  by_cases a1 : 9*g 6 ≤ 87*g 1
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
      apply ratio_clear hq 10 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · have a1' : 87*g 1 < 9*g 6 := lt_of_not_ge a1
    by_cases a2 : 89*g 1 ≤ 9*g 6
    · by_cases a3 : 9*g 6 ≤ 95*g 1
      · exfalso
        have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
          apply ratio_clear hq 11 <;> norm_num <;> linarith
        exact (not_lt_of_ge hcl) hw
      · have a3' : 95*g 1 < 9*g 6 := lt_of_not_ge a3
        by_cases a4 : 97*g 1 ≤ 9*g 6
        · by_cases a5 : 9*g 6 ≤ 103*g 1
          · exfalso
            have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
              apply ratio_clear hq 12 <;> norm_num <;> linarith
            exact (not_lt_of_ge hcl) hw
          · have a5' : 103*g 1 < 9*g 6 := lt_of_not_ge a5
            by_cases a6 : 105*g 1 ≤ 9*g 6
            · exfalso
              have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
                apply ratio_clear hq 13 <;> norm_num <;> linarith
              exact (not_lt_of_ge hcl) hw
            · have a6' : 9*g 6 < 105*g 1 := lt_of_not_ge a6
              have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 13
                (by norm_num; linarith) (by norm_num; linarith)
              refine Or.inr (Or.inr ⟨a5', a6', ?_⟩)
              calc nextOpening (g 6) (9/g 1/8) = (((13:ℤ):ℝ)+1/8)/g 6 := hz.2
                   _ = 105/g 6/8 := by ring
        · have a4' : 9*g 6 < 97*g 1 := lt_of_not_ge a4
          have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 12
            (by norm_num; linarith) (by norm_num; linarith)
          refine Or.inr (Or.inl ⟨a3', a4', ?_⟩)
          calc nextOpening (g 6) (9/g 1/8) = (((12:ℤ):ℝ)+1/8)/g 6 := hz.2
               _ = 97/g 6/8 := by ring
    · have a2' : 9*g 6 < 89*g 1 := lt_of_not_ge a2
      have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 11
        (by norm_num; linarith) (by norm_num; linarith)
      refine Or.inl ⟨a1', a2', ?_⟩
      calc nextOpening (g 6) (9/g 1/8) = (((11:ℤ):ℝ)+1/8)/g 6 := hz.2
           _ = 89/g 6/8 := by ring

/-- x6 in lap 11 at 9/g1 forces x5 in way (23·9·26/87 < 63; 1513/63 < 25). -/
theorem uf_x6a_forces_x5 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (a : 87*g 1 < 9*g 6) (b : 9*g 6 < 89*g 1) :
    23*g 1 < 9*g 5 ∧ 9*g 5 < 25*g 1 := by
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  exact ⟨by linarith, by linarith⟩

/-- x6 in lap 12 at 9/g1 forces x3 in way (855 = 9·95 = 15·57; 873/55 < 17). -/
theorem uf_x6b_forces_x3 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (a : 95*g 1 < 9*g 6) (b : 9*g 6 < 97*g 1) :
    15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1 := by
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  exact ⟨by linarith, by linarith⟩

/-- Latest-opening bound at 9/g1 from per-window comparisons. -/
theorem uf_V1_next_le {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    {T : ℝ}
    (h3 : 15*g 1 < 9*g 3 → 9*g 3 < 17*g 1 → 17/g 3 ≤ T)
    (h5 : 23*g 1 < 9*g 5 → 9*g 5 < 25*g 1 → 25/g 5 ≤ T)
    (h6a : 87*g 1 < 9*g 6 → 9*g 6 < 89*g 1 → 89/g 6 ≤ T)
    (h6b : 95*g 1 < 9*g 6 → 9*g 6 < 97*g 1 → 97/g 6 ≤ T)
    (h6c : 103*g 1 < 9*g 6 → 9*g 6 < 105*g 1 → 105/g 6 ≤ T) :
    ∀ d ∈ readings g, InWay d (9/g 1/8) → nextOpening d (9/g 1/8) ≤ T/8 := by
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi3 : i = 3
  · subst i
    obtain ⟨a, b, hn⟩ := uf_V1_x3_inway hp hc hw
    rw [hn]
    exact div_le_div_of_nonneg_right (h3 a b) (by norm_num)
  · by_cases hi5 : i = 5
    · subst i
      obtain ⟨a, b, hn⟩ := uf_V1_x5_inway hp hc hw
      rw [hn]
      exact div_le_div_of_nonneg_right (h5 a b) (by norm_num)
    · by_cases hi6 : i = 6
      · subst i
        rcases uf_V1_x6_inway hp hc hw with ⟨a, b, hn⟩ | ⟨a, b, hn⟩ | ⟨a, b, hn⟩
        · rw [hn]
          exact div_le_div_of_nonneg_right (h6a a b) (by norm_num)
        · rw [hn]
          exact div_le_div_of_nonneg_right (h6b a b) (by norm_num)
        · rw [hn]
          exact div_le_div_of_nonneg_right (h6c a b) (by norm_num)
      · exact ((not_lt_of_ge (uf_V1_core hp hc i hi3 hi5 hi6)) hw).elim

#print axioms uf_ctx
#print axioms uf_derived
#print axioms uf_V1_core
#print axioms uf_V1_x3_inway
#print axioms uf_V1_x5_inway
#print axioms uf_V1_x6_inway
#print axioms uf_x6a_forces_x5
#print axioms uf_x6b_forces_x3
#print axioms uf_V1_next_le

end N8Review.ClaudeRoot1UFresh
