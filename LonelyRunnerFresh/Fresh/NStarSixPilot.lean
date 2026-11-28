import Mathlib
import Fresh.NStarSixWide
import Fresh.NStarFiveFinal
import Fresh.NStarFiveReduce

/-!
# `NStarK 6`: pilot skeleton (2026-11-29)

New file; nothing existing is edited.  The level-6 decomposition on sorted readings
`1 ≤ a ≤ b ≤ c ≤ d`:

* `sorted6_fast` [L]: the fast top (`5·c < d`) from `NStarK 5` by the ladder.
* `wide_ratio6` (`Fresh.NStarSixWide`) [L]: the analytic wide-ratio family inside the slow regime
  (`b ≥ (5/2)·a`, `c ≥ (5/2)·b`, `d ≤ 5·c`).
* `sorted6_of` [L]: the full sorted statement from the analytic pieces plus two data hypotheses
  covering the generated regions — `hfi`, the fast-interior strip (`5·b < c`, `d ≤ 5·c`; the
  margin-window witness form is falsified there, 414/4000 exact samples, see
  `experiments/n8/nstar6_margin_falsify_v1.out`), and the two tree regions (`hmid`: `b ≤ (5/2)·a`
  with `c ≥ (5/2)·b` — the rotation/window bands at level 6; `hct`: `c ≤ (5/2)·b`, the c-tight
  bulk including the thin no-`c/3`-window residual).
* `exists_sorted4`, `nStarK_six_of`, `nStarK_six_of_data` [L]: the sorted reduction to `NStarK 6`
  (any admissible 5-set is a permutation-with-repeats of a sorted 4-tuple; `List.mergeSort`
  supplies the permutation).
-/

open Classical

namespace Fresh.NStarSixPilot

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix Fresh.NStarSixWide
  Fresh.NStarFiveFinal Fresh.NStarFiveReduce

/-- The fast top of the sorted level-6 statement, from `NStarK 5`. -/
theorem sorted6_fast {a b c d : ℝ} (h1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hfast : 5 * c < d) : ClearInRange 6 ({1, a, b, c, d} : Finset ℝ) := by
  have hS1 : (1 : ℝ) ∈ ({1, a, b, c, d} : Finset ℝ) := by simp
  have hge : ∀ s ∈ ({1, a, b, c, d} : Finset ℝ), 1 ≤ s := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hcard : ({1, a, b, c, d} : Finset ℝ).card ≤ 5 := by
    have h1 : ({1, a, b, c, d} : Finset ℝ) = insert d ({1, a, b, c} : Finset ℝ) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h1]
    have h2 := Finset.card_insert_le d ({1, a, b, c} : Finset ℝ)
    have h3 : ({1, a, b, c} : Finset ℝ).card ≤ 4 := Finset.card_le_four
    omega
  have hdS : d ∈ ({1, a, b, c, d} : Finset ℝ) := by simp
  have h := nStarK_succ_fast (k := 5) (by norm_num) nStarK_five hS1 hge hcard (V := d) hdS
    (fun s hs hne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
      · push_cast; linarith
      · push_cast; linarith
      · exact absurd rfl hne)
  have e : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
  rw [e] at h
  exact h

#print axioms sorted6_fast

/-- The full sorted level-6 statement from the analytic pieces and the two generated-region data
hypotheses. -/
theorem sorted6_of
    (hfi : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → 5 * b < c → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hmid : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 5 * c → c ≤ 5 * b →
      ¬(5 / 2 ≤ a ∧ 5 / 2 * a ≤ b ∧ 5 / 2 * b ≤ c) →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hct : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → c ≤ 5 / 2 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    {a b c d : ℝ} (h1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ClearInRange 6 ({1, a, b, c, d} : Finset ℝ) := by
  rcases le_or_gt d (5 * c) with hslow | hfast
  · -- slow regime: d ≤ 5c
    rcases le_or_gt c (5 * b) with hcl | hfip
    · -- cluster: c ≤ 5b
      rcases le_or_gt c (5 / 2 * b) with hcm | hcw
      · exact hct a b c d h1 hab hbc hcd hcm hslow
      · rcases le_or_gt (5 / 2) a with ha52 | ha52
        · rcases le_or_gt (5 / 2 * a) b with hbm | hbw
          · -- the analytic wide-ratio family
            have he : ({1, a, b, c, d} : Finset ℝ) = insert d ({1, a, b, c} : Finset ℝ) := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            rw [he]
            exact wide_ratio6 ha52 hab hbm hbc (le_of_lt hcw) hcd
          · exact hmid a b c d h1 hab hbc hcd hslow hcl
              (fun hh => by rcases hh with ⟨_, h2, _⟩; linarith)
        · exact hmid a b c d h1 hab hbc hcd hslow hcl
            (fun hh => by rcases hh with ⟨h1, _, _⟩; linarith)
    · exact hfi a b c d h1 hab hbc hcd hfip hslow
  · exact sorted6_fast h1 hab hbc (by linarith)

#print axioms sorted6_of

/-- Four reals are a permutation of a componentwise-sorted quadruple (`List.mergeSort`). -/
theorem exists_sorted4 (x y z w : ℝ) :
    ∃ u₁ u₂ u₃ u₄ : ℝ, u₁ ≤ u₂ ∧ u₂ ≤ u₃ ∧ u₃ ≤ u₄ ∧ ({x, y, z, w} : Finset ℝ) = {u₁, u₂, u₃, u₄} := by
  have hpp : List.Pairwise (fun x1 x2 : ℝ => x1 ≤ x2)
      (List.mergeSort [x, y, z, w] (fun x1 x2 : ℝ => decide (x1 ≤ x2))) :=
    List.pairwise_mergeSort' (r := fun x1 x2 : ℝ => x1 ≤ x2) _
  have hpm : List.Perm
      (List.mergeSort [x, y, z, w] (fun x1 x2 : ℝ => decide (x1 ≤ x2))) [x, y, z, w] :=
    List.mergeSort_perm _ (fun x1 x2 : ℝ => decide (x1 ≤ x2))
  obtain ⟨m, hm, hp⟩ : ∃ m : List ℝ, m.Pairwise (· ≤ ·) ∧ List.Perm m [x, y, z, w] :=
    ⟨_, hpp, hpm⟩
  cases m with
  | nil => have := hp.length_eq; simp at this
  | cons u₁ tl => cases tl with
    | nil => have := hp.length_eq; simp at this
    | cons u₂ tl2 => cases tl2 with
      | nil => have := hp.length_eq; simp at this
      | cons u₃ tl3 => cases tl3 with
        | nil => have := hp.length_eq; simp at this
        | cons u₄ tl4 => cases tl4 with
          | nil =>
            refine ⟨u₁, u₂, u₃, u₄, ?_, ?_, ?_, ?_⟩
            · rw [List.pairwise_cons] at hm
              simpa using hm.1 u₂ (by simp)
            · rw [List.pairwise_cons] at hm
              obtain ⟨_, hm⟩ := hm
              rw [List.pairwise_cons] at hm
              simpa using hm.1 u₃ (by simp)
            · rw [List.pairwise_cons] at hm
              obtain ⟨_, hm⟩ := hm
              rw [List.pairwise_cons] at hm
              obtain ⟨_, hm⟩ := hm
              rw [List.pairwise_cons] at hm
              simpa using hm.1 u₄ (by simp)
            · ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              have him := hp.mem_iff (a := t)
              simp [List.mem_cons] at him
              exact him.symm
          | cons _ _ => have := hp.length_eq; simp at this

#print axioms exists_sorted4

/-- The sorted reduction: `NStarK 6` from the sorted 4-tuple statement. -/
theorem nStarK_six_of
    (h : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ)) : NStarK 6 := by
  intro S hS1 hge hcard
  have hTc : (S.erase 1).card ≤ 4 := by
    rw [Finset.card_erase_of_mem hS1]
    simp at hcard
    omega
  -- one uniform finishing step from a 4-tuple covering the readings besides 1
  have finish : ∀ x y z w : ℝ, (∀ u ∈ ({x, y, z, w} : Finset ℝ), 1 ≤ u) →
      S.erase 1 ⊆ {x, y, z, w} → ClearInRange 6 S := by
    intro x y z w hb hxyzw
    obtain ⟨u₁, u₂, u₃, u₄, hu12, hu23, hu34, hset⟩ := exists_sorted4 x y z w
    have hgeu : ∀ u ∈ ({u₁, u₂, u₃, u₄} : Finset ℝ), 1 ≤ u := by
      intro u hu
      rw [← hset] at hu
      exact hb u hu
    have hsub : S ⊆ ({1, u₁, u₂, u₃, u₄} : Finset ℝ) := by
      intro t ht
      by_cases ht1 : t = 1
      · rw [ht1]; simp
      · have ht' := hxyzw (Finset.mem_erase.mpr ⟨ht1, ht⟩)
        rw [hset] at ht'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        rcases ht' with rfl | rfl | rfl | rfl <;> simp
    exact clear_mono hsub
      (h u₁ u₂ u₃ u₄ (hgeu u₁ (by simp)) hu12 hu23 hu34)
  interval_cases hc : (S.erase 1).card
  · refine finish 1 1 1 1 (by simp) ?_
    rw [Finset.card_eq_zero] at hc
    rw [hc]
    simp
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hx1 : 1 ≤ x := hge x (Finset.mem_of_mem_erase (by rw [hx]; simp))
    refine finish x x x x ?_ (by rw [hx]; simp)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp_all
  · obtain ⟨x, y, -, hxy⟩ := Finset.card_eq_two.mp hc
    have hx1 : 1 ≤ x := hge x (Finset.mem_of_mem_erase (by rw [hxy]; simp))
    have hy1 : 1 ≤ y := hge y (Finset.mem_of_mem_erase (by rw [hxy]; simp))
    refine finish x y y y ?_ (by rw [hxy]; simp)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp_all
  · obtain ⟨x, y, z, -, -, -, hxyz⟩ := Finset.card_eq_three.mp hc
    have hx1 : 1 ≤ x := hge x (Finset.mem_of_mem_erase (by rw [hxyz]; simp))
    have hy1 : 1 ≤ y := hge y (Finset.mem_of_mem_erase (by rw [hxyz]; simp))
    have hz1 : 1 ≤ z := hge z (Finset.mem_of_mem_erase (by rw [hxyz]; simp))
    refine finish x y z z ?_ (by rw [hxyz]; simp)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp_all
  · obtain ⟨x, y, z, w, -, -, -, -, -, -, hxyzw⟩ := Finset.card_eq_four.mp hc
    refine finish x y z w ?_ (by rw [hxyzw])
    intro u hu
    exact hge u (Finset.mem_of_mem_erase
      (show u ∈ S.erase 1 by rw [hxyzw]; exact hu))

#print axioms nStarK_six_of

/-- `NStarK 6` from the two generated-region data hypotheses. -/
theorem nStarK_six_of_data
    (hfi : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → 5 * b < c → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hmid : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 5 * c → c ≤ 5 * b →
      ¬(5 / 2 ≤ a ∧ 5 / 2 * a ≤ b ∧ 5 / 2 * b ≤ c) →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hct : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → c ≤ 5 / 2 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ)) :
    NStarK 6 :=
  nStarK_six_of fun a b c d h1 hab hbc hcd => sorted6_of hfi hmid hct h1 hab hbc hcd

#print axioms nStarK_six_of_data

end Fresh.NStarSixPilot
