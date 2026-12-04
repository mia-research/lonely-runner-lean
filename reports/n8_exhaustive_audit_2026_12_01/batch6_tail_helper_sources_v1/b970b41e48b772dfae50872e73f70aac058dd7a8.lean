import Fresh.TailStructuralReduction
import Fresh.WindowObstruction
import Fresh.BandClearPoint

namespace Fresh.FiniteRelations

open Set Fresh.Harmonic

/-- The capped branch allows the sixth reading to be arbitrarily large.
This condition is strict clearance for precisely those six-reading prefixes. -/
def StrictFifthCappedPrefix (B : ℝ) : Prop :=
  ∀ r : Fin 5 → ℝ, 1 ≤ r 0 → Monotone r → r 3 ≤ B →
    ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ i, (1/8 : ℝ) < distInt (r i*t)

/-- Bounded subdomains of the actual prefix domain have uniform append
cutoffs once pointwise strict clearance is known. -/
private theorem append_fifth_capped {n : ℕ} (hn : n ≤ 3) {B D : ℝ}
    (hPrefix : StrictFifthCappedPrefix B) :
    ∃ C : ℝ, ∀ (r : Fin 5 → ℝ) (v : Fin n → ℝ),
      1 ≤ r 0 → Monotone r → r 3 ≤ B → r 4 ≤ D → (∀ i, C < v i) →
      ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
        (∀ i, (1/8 : ℝ) < distInt (r i*t)) ∧
          ∀ i, (1/8 : ℝ) < distInt (v i*t) := by
  let W : Set ℝ := Ioo (1/8) (7/8) ∪ Ioo (9/8) (15/8)
  let K : Set (Fin 5 → ℝ) := {r | 1 ≤ r 0 ∧ Monotone r ∧ r 3 ≤ B ∧ r 4 ≤ D}
  have closed : IsClosed K := by
    have hmono : IsClosed {r : Fin 5 → ℝ | Monotone r} := by
      have eq : {r : Fin 5 → ℝ | Monotone r} =
          ⋂ p : {p : Fin 5 × Fin 5 // p.1 ≤ p.2}, {r | r p.val.1 ≤ r p.val.2} := by
        ext r
        simp only [mem_setOf_eq, mem_iInter, Monotone]
        exact ⟨fun h p => h p.property, fun h i j hij => h ⟨(i,j),hij⟩⟩
      rw [eq]
      exact isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      (hmono.inter ((isClosed_le (continuous_apply 3) continuous_const).inter
        (isClosed_le (continuous_apply 4) continuous_const)))
  have compact : IsCompact K :=
    (isCompact_Icc : IsCompact (Icc (1 : Fin 5 → ℝ) (fun _ => D))).of_isClosed_subset closed
      (fun r hr => ⟨fun i => hr.1.trans (hr.2.1 (Fin.zero_le i)),
        fun i => (hr.2.1 (Fin.le_last i)).trans hr.2.2.2⟩)
  let G : Set ((Fin 5 → ℝ) × ℝ) := {x | x.2 ∈ W ∧
    ∀ i, (1/8 : ℝ) < distInt (x.1 i*x.2)}
  have hd : Continuous distInt := by
    convert (AddCircle.continuous_mk' (1 : ℝ)).norm using 1
    funext x
    exact UnitAddCircle.norm_eq.symm
  have hopen : IsOpen G := by
    have eq : G = (Prod.snd ⁻¹' W) ∩
        ⋂ i : Fin 5, {x : (Fin 5 → ℝ) × ℝ | (1/8 : ℝ) < distInt (x.1 i*x.2)} := by
      ext x
      simp [G]
    rw [eq]
    exact ((isOpen_Ioo.union isOpen_Ioo).preimage continuous_snd).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hd.comp (by fun_prop)))
  obtain ⟨δ,hδ,h⟩ := uniform_interval_in_open compact hopen
    (fun r hr => hPrefix r hr.1 hr.2.1 hr.2.2.1)
  refine ⟨3/(2*δ), fun r v h₀ hm h₃ h₄ hv => ?_⟩
  obtain ⟨t,ht⟩ := h r ⟨h₀,hm,h₃,h₄⟩
  obtain ⟨s,hs,hf⟩ := at_most_three_fast_on_interval hn v (show 0 < 2*δ by positivity)
    (u := t-δ) (v := t+δ) (by linarith) hv
  exact ⟨s,(ht s ⟨hs.1.le,hs.2.le⟩).1,(ht s ⟨hs.1.le,hs.2.le⟩).2,hf⟩

/-- The exact obstruction to bounding the last reading on the capped
branch is a six-reading prefix with no strict witness in either window. -/
theorem strictFifthCappedPrefix_iff_tail_cutoff (B : ℝ) :
    StrictFifthCappedPrefix B ↔
      ∃ C : ℝ, ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → g 4 ≤ B →
        C < g 6 → Fresh.BandNoCarve.BandClearPoint g := by
  constructor
  · intro hPrefix
    obtain ⟨D, append₂⟩ := append_fifth_capped (n := 2) (D := B) (by decide) hPrefix
    obtain ⟨C, append₁⟩ := append_fifth_capped (n := 1) (D := D) (by decide) hPrefix
    refine ⟨C, fun g pin ordered cap fast => ?_⟩
    have lower : 1 ≤ g 1 := pin ▸ ordered (by decide : (0 : Fin 7) ≤ 1)
    have make (t : ℝ) (ht : t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8))
        (h : ∀ i : Fin 7, i ≠ 0 → (1/8 : ℝ) ≤ distInt (g i*t)) :
        Fresh.BandNoCarve.BandClearPoint g := by
      refine ⟨8*t, ?_, ?_, ?_, fun i => ?_⟩
      · rcases ht with ht | ht <;> linarith [ht.1]
      · rcases ht with ht | ht <;> linarith [ht.2]
      · rcases ht with ht | ht
        · exact Or.inl (by linarith [ht.2])
        · exact Or.inr (by linarith [ht.1])
      rw [show 8*t/8 = t by ring]
      by_cases hi : i = 0
      · subst i
        rw [pin, one_mul]
        rcases ht with ht | ht
        · apply Fresh.Localisation.clear_of_window 0 <;> norm_num <;> linarith [ht.1,ht.2]
        · apply Fresh.Localisation.clear_of_window 1 <;> norm_num <;> linarith [ht.1,ht.2]
      · exact h i hi
    by_cases hD : D < g 5
    · let r : Fin 5 → ℝ := ![g 1,g 2,g 3,g 4,g 4]
      let v : Fin 2 → ℝ := ![g 5,g 6]
      have hm : Monotone r := by
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        fin_cases i
        · exact ordered (by decide : (1 : Fin 7) ≤ 2)
        · exact ordered (by decide : (2 : Fin 7) ≤ 3)
        · exact ordered (by decide : (3 : Fin 7) ≤ 4)
        · exact le_rfl
      have hf (i : Fin 2) : D < v i := by
        fin_cases i
        · exact hD
        · exact hD.trans_le (ordered (by decide : (5 : Fin 7) ≤ 6))
      obtain ⟨t,ht,slow,clear⟩ := append₂ r v lower hm cap cap hf
      apply make t ht
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact (slow 0).le
      · exact (slow 1).le
      · exact (slow 2).le
      · exact (slow 3).le
      · exact (clear 0).le
      · exact (clear 1).le
    · let r : Fin 5 → ℝ := ![g 1,g 2,g 3,g 4,g 5]
      have hm : Monotone r := by
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        fin_cases i
        · exact ordered (by decide : (1 : Fin 7) ≤ 2)
        · exact ordered (by decide : (2 : Fin 7) ≤ 3)
        · exact ordered (by decide : (3 : Fin 7) ≤ 4)
        · exact ordered (by decide : (4 : Fin 7) ≤ 5)
      obtain ⟨t,ht,slow,clear⟩ :=
        append₁ r (fun _ => g 6) lower hm cap (le_of_not_gt hD) (fun _ => fast)
      apply make t ht
      intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact (slow 0).le
      · exact (slow 1).le
      · exact (slow 2).le
      · exact (slow 3).le
      · exact (slow 4).le
      · exact (clear 0).le
  · rintro ⟨C, cutoff⟩ r lower ordered cap
    let q : Fin 6 → ℝ := Fin.cons 1 r
    have qp (i : Fin 6) : 0 < q i := by
      refine Fin.cases zero_lt_one (fun j => zero_lt_one.trans_le ?_) i
      exact lower.trans (ordered (Fin.zero_le j))
    have anchor : ∃ i, q i = 1 := ⟨0,rfl⟩
    have append : ∃ D : ℝ, ∀ v : Fin 1 → ℝ, (∀ j, D < v j) →
        ∃ t, InWindows t ∧ (∀ i, (1/8 : ℝ) ≤ distInt (q i*t)) ∧
          ∀ j, (1/8 : ℝ) ≤ distInt (v j*t) := by
      refine ⟨max C (r 4), fun v hv => ?_⟩
      let g : Fin 7 → ℝ := Fin.snoc q (v 0)
      have hm : Monotone g := by
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        fin_cases i
        · exact lower
        · exact ordered (by decide : (0 : Fin 5) ≤ 1)
        · exact ordered (by decide : (1 : Fin 5) ≤ 2)
        · exact ordered (by decide : (2 : Fin 5) ≤ 3)
        · exact ordered (by decide : (3 : Fin 5) ≤ 4)
        · exact ((le_max_right C (r 4)).trans_lt (hv 0)).le
      obtain ⟨R,h₁,h₁₅,hW,clear⟩ := cutoff g rfl hm cap ((le_max_left _ _).trans_lt (hv 0))
      refine ⟨R/8, ?_, fun i => ?_, fun j => ?_⟩
      · rcases hW with h | h
        · exact Or.inl ⟨by linarith,by linarith⟩
        · exact Or.inr ⟨by linarith,by linarith⟩
      · simpa [g] using clear i.castSucc
      · have eq : j = 0 := Subsingleton.elim _ _
        subst j
        simpa [g] using clear (Fin.last 6)
    obtain ⟨t,ht,h⟩ := (strict_window_iff_fast_append q qp anchor
      (by decide : 0 < 1) (by decide : 1 ≤ 3)).mpr append
    have hp : (1/8 : ℝ) < distInt t := by simpa [q] using h 0
    refine ⟨t, ?_, fun i => h i.succ⟩
    have away (z : ℤ) : (1/8 : ℝ) < |t - (z : ℝ)| :=
      hp.trans_le (Fresh.Localisation.distInt_le t z)
    have h₀ := away 0
    have h₁ := away 1
    have h₂ := away 2
    norm_num at h₀ h₁ h₂
    rcases ht with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · left
      rw [abs_of_nonneg (by linarith : 0 ≤ t)] at h₀
      rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)] at h₁
      exact ⟨h₀,by linarith⟩
    · right
      rw [abs_of_nonneg (by linarith : 0 ≤ t - 1)] at h₁
      rw [abs_of_nonpos (by linarith : t - 2 ≤ 0)] at h₂
      exact ⟨by linarith,by linarith⟩

#print axioms strictFifthCappedPrefix_iff_tail_cutoff

end Fresh.FiniteRelations
