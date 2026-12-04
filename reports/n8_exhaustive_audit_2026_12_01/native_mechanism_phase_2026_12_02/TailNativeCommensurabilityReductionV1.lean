import Fresh.DistIntFract
import Fresh.Nv_RealSevenN

/-!
Rules: 1, 5, 6, 7, 13, 15, 16, 18, 21.

This extracts the two row branches of `Fresh/Nv_RealTransferN.lean` at order
eight. The nonparallel branch uses the exact merge, the retained proof in
`Fresh/Nv_RealSevenN.lean`, and the paid stepping lemma from
`Fresh/Nv_ManyDirectionsN.lean`. The header of `Fresh/NativeOrders.lean`
records the owner's ruling that orders three through seven are native and
may be reused. The integer model is auxiliary to the proof on disparity
readings. The parallel branch leaves an integer clearance problem with an
unrestricted positive denominator.
-/

namespace N8Review.TailNativeCommensurabilityReductionV1

open Fresh LRC.SpecN LRC.OrderFiveN

/-- A pinned monotone vector of seven real disparity readings has a positive
clear time or has one common integer scale. Failure of unrestricted clearance
forces the integer branch. A two-band exclusion still allows the first branch
through a later witness. -/
theorem positive_clear_or_native_commensurate (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (hgmono : Monotone g) :
    (∃ T : ℝ, 0 < T ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * T)) ∨
    ∃ (D : ℕ) (h : Fin 7 → ℕ), 0 < D ∧ h 0 = D ∧
      (∀ i, 0 < h i) ∧ Monotone h ∧ ∀ i, g i = (h i : ℝ) / (D : ℝ) := by
  classical
  have hgpos : ∀ i, 0 < g i := by
    intro i
    have hle := hgmono (Fin.zero_le i)
    rw [pin] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  let ds : Finset ℝ := Finset.univ.image g
  have hgmem (i : Fin 7) : g i ∈ ds := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hdsnz : ∀ x ∈ ds, x ≠ 0 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hgpos i).ne'
  obtain ⟨d, β, hβ, l, hl0, a, ha⟩ := exists_rows ds hdsnz ⟨g 0, hgmem 0⟩
  let A : Fin 7 → Fin (d + 1) → ℤ := fun i => a (g i)
  have hrep (i : Fin 7) : g i = l * speed β (A i) := ha _ (hgmem i)
  have hAnz (i : Fin 7) : A i ≠ 0 := by
    intro hi
    have hz := hrep i
    rw [hi, speed_zero, mul_zero] at hz
    exact (hgpos i).ne' hz
  by_cases hparallel : ∀ i j, Parallel (A i) (A j)
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp (hAnz 0)
    have hpReal : (A 0 p : ℝ) ≠ 0 := by exact_mod_cast hp
    set unit : ℝ := l * speed β (A 0) / (A 0 p : ℝ) with hunit
    have hgu (i : Fin 7) : g i = unit * (A i p : ℝ) := by
      have hsp := speed_mul_of_parallel β (hparallel i 0) p
      rw [hrep i, hunit]
      field_simp
      linear_combination hsp
    set m : Fin 7 → ℕ := fun i => (A i p).natAbs with hm
    have hgm (i : Fin 7) : g i = |unit| * (m i : ℝ) := by
      have hpos := hgpos i
      rw [hgu i] at hpos ⊢
      rw [← abs_of_pos hpos, abs_mul, hm]
      simp only [Nat.cast_natAbs, Int.cast_abs]
    have hmpos (i : Fin 7) : 0 < m i := by
      rcases Nat.eq_zero_or_pos (m i) with hi | hi
      · have hz := hgm i
        simp only [hi, Nat.cast_zero, mul_zero] at hz
        exact ((hgpos i).ne' hz).elim
      · exact hi
    have hpin : (1 : ℝ) = |unit| * (m 0 : ℝ) := by simpa only [pin] using hgm 0
    have hden : (0 : ℝ) < (m 0 : ℝ) := by exact_mod_cast hmpos 0
    have hprod : 0 < |unit| * (m 0 : ℝ) := by rw [← hpin]; exact zero_lt_one
    have hunitpos : 0 < |unit| := pos_of_mul_pos_left hprod hden.le
    have hunit_inv : |unit| = 1 / (m 0 : ℝ) := (eq_div_iff hden.ne').2 hpin.symm
    have hmmono : Monotone m := by
      intro i j hij
      have hle := hgmono hij
      rw [hgm i, hgm j] at hle
      have hcast : (m i : ℝ) ≤ (m j : ℝ) := (mul_le_mul_iff_of_pos_left hunitpos).mp hle
      exact_mod_cast hcast
    refine Or.inr ⟨m 0, m, hmpos 0, rfl, hmpos, hmmono, fun i => ?_⟩
    rw [hgm i, hunit_inv]
    ring
  · push Not at hparallel
    obtain ⟨i0, j0', hnp⟩ := hparallel
    obtain ⟨y, hy, i1, j1, hij, hmerge⟩ :=
      LRC.OrderSevenN.exists_merge_model_all A hAnz ⟨i0, j0', hnp⟩
    have hd : 0 < d := by
      by_contra hd0
      apply hnp
      intro p q
      have hpq : p = q := by
        apply Fin.ext
        have := p.isLt
        have := q.isLt
        omega
      rw [hpq]
    let j0 : Fin d := ⟨0, hd⟩
    set w : Fin 7 → ℝ := fun i => |(dotZ y (A i) : ℝ)| with hw
    let W : Finset ℝ := Finset.univ.image w
    have hWpos : ∀ x ∈ W, 0 < x := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (by exact_mod_cast hy i)
    -- [PROVISIONAL: counting tool] The merged model has at most six readings.
    have hWcard : W.card ≤ 6 := by
      have hle : W.card ≤ 7 := le_trans Finset.card_image_le (by simp)
      by_contra hgt
      have hfull : W.card = (Finset.univ : Finset (Fin 7)).card := by simp; omega
      have hinj := Finset.card_image_iff.mp hfull
      apply hij
      apply hinj (Finset.mem_coe.mpr (Finset.mem_univ i1)) (Finset.mem_coe.mpr (Finset.mem_univ j1))
      simp only [hw]
      rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hmerge]
    obtain ⟨τ, -, hτclear⟩ :=
      LRC.OrderSevenN.existenceAtN_seven W hWpos (by simpa using hWcard)
    have hτ : ∀ r ∈ Finset.univ.image A,
        ((8 : ℝ) - 1)⁻¹ ≤ circDist ((dotZ y r : ℝ) * τ) := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      have hi := hτclear (w i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [hw, circDist_abs_mul] at hi
      simpa only [show (8 : ℝ) - 1 = 7 by norm_num, Nat.cast_ofNat] using hi
    obtain ⟨t, ht, hlt⟩ := lonely_of_model_many (n := 8) (by decide) hβ j0
      ⟨A 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ y hτ
    refine Or.inl ⟨t / |l|, div_pos ht (abs_pos.mpr hl0), fun i => ?_⟩
    have hi := hlt (A i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hcirc (x : ℝ) : circDist x = distInt x := by
      unfold circDist
      exact (Fresh.distInt_eq_fract x).symm
    rw [← hcirc, hrep i]
    rcases abs_choice l with h | h
    · rw [h, show l * speed β (A i) * (t / l) = speed β (A i) * t by field_simp]
      simpa [one_div] using hi
    · rw [h, show l * speed β (A i) * (t / -l) = -(speed β (A i) * t) by field_simp,
        circDist.symm_neg]
      simpa [one_div] using hi

#print axioms positive_clear_or_native_commensurate

end N8Review.TailNativeCommensurabilityReductionV1
