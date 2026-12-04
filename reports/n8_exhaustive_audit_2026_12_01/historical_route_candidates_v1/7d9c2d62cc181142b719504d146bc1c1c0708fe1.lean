import Fresh.Localisation

namespace Fresh.FiniteRelations

open Set

/-- Strict clearance for the five unpinned readings of a six-reading
prefix, inside the open windows of the pinned reading. -/
def StrictSixPrefix (B : ℝ) : Prop :=
  ∀ r : Fin 5 → ℝ, (∀ i, 1 ≤ r i) → (∀ i, r i ≤ B) →
    ∃ t ∈ Ioo (1/8:ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ i, (1/8:ℝ) < distInt (r i*t)

/-- The output of a dispatcher before bounding its final two rates. -/
def TailDispatch (line : (Fin 5 → ℝ) → Prop) (six : (Fin 6 → ℝ) → Prop)
    (B : ℝ) (index : Fin 3) : Prop :=
  ∀ (a b c : ℝ) (v : Fin 3 → ℝ), 1 ≤ a → a ≤ b → b ≤ c →
    (∀ i, c ≤ v i) → Monotone v →
    (∃ t ∈ Icc (1/8:ℝ) (7/8) ∪ Icc (9/8) (15/8),
      (1/8:ℝ) ≤ distInt t ∧ (1/8:ℝ) ≤ distInt (a*t) ∧
      (1/8:ℝ) ≤ distInt (b*t) ∧ (1/8:ℝ) ≤ distInt (c*t) ∧
      ∀ i, (1/8:ℝ) ≤ distInt (v i*t)) ∨
    line (Fin.cons b (Fin.cons c v)) ∨ six (Fin.cons a (Fin.cons b (Fin.cons c v))) ∨
    v index ≤ B

/-- One prefix theorem handles both the one-fast and two-fast branches.
Repeat the pinned reading in the shorter prefix. The remaining bounded
branch has a bound on the entire tuple. -/
theorem complete_tail_dispatch
    {line : (Fin 5 → ℝ) → Prop} {six : (Fin 6 → ℝ) → Prop}
    {B : ℝ} (hB : 1 ≤ B)
    (dispatch : TailDispatch line six B 0)
    (prefixClear : ∀ B : ℝ, 1 ≤ B → StrictSixPrefix B)
    (append : ∀ (n : ℕ), n ≤ 2 → ∀ B : ℝ, StrictSixPrefix B →
      ∃ C : ℝ, ∀ (r : Fin 5 → ℝ) (v : Fin n → ℝ),
        (∀ i, 1 ≤ r i) → (∀ i, r i ≤ B) → (∀ i, C < v i) →
        ∃ t ∈ Ioo (1/8:ℝ) (7/8) ∪ Ioo (9/8) (15/8),
          (∀ i, (1/8:ℝ) < distInt (r i*t)) ∧
          ∀ i, (1/8:ℝ) < distInt (v i*t)) :
    ∃ B' : ℝ, B ≤ B' ∧ TailDispatch line six B' 2 := by
  let W := Ioo (1/8:ℝ) (7/8) ∪ Ioo (9/8) (15/8)
  obtain ⟨C₂,append₂⟩ := append 2 (by decide) B (prefixClear B hB)
  let B₂ := max B C₂
  have hB₂ : B ≤ B₂ := le_max_left _ _
  obtain ⟨C₁,append₁⟩ := append 1 (by decide) B₂ (prefixClear B₂ (hB.trans hB₂))
  refine ⟨max B₂ C₁,hB₂.trans (le_max_left _ _),
    fun a b c v ha hab hbc hv ordered => ?_⟩
  rcases dispatch a b c v ha hab hbc hv ordered with clear | line | plane | capped
  · exact Or.inl clear
  · exact Or.inr (Or.inl line)
  · exact Or.inr (Or.inr (Or.inl plane))
  have aLower := ha
  have bLower := ha.trans hab
  have cLower := bLower.trans hbc
  have vLower (i : Fin 3) := cLower.trans (hv i)
  have cUpper := (hv 0).trans capped
  have bUpper := hbc.trans cUpper
  have aUpper := hab.trans bUpper
  have pin {t : ℝ} (ht : t ∈ W) : t ∈ Icc (1/8:ℝ) (7/8) ∪ Icc (9/8) (15/8) ∧ (1/8:ℝ) ≤ distInt t := by
    rcases ht with h | h
    · refine ⟨Or.inl ⟨h.1.le,h.2.le⟩,?_⟩
      apply Fresh.Localisation.clear_of_window 0 <;> norm_num <;> linarith [h.1,h.2]
    · refine ⟨Or.inr ⟨h.1.le,h.2.le⟩,?_⟩
      apply Fresh.Localisation.clear_of_window 1 <;> norm_num <;> linarith [h.1,h.2]
  by_cases fast₂ : C₂ < v 1
  · let r : Fin 5 → ℝ := ![a,b,c,v 0,1]
    let f : Fin 2 → ℝ := ![v 1,v 2]
    have hrl (i : Fin 5) : 1 ≤ r i := by
      fin_cases i
      · exact aLower
      · exact bLower
      · exact cLower
      · exact vLower 0
      · exact le_rfl
    have hru (i : Fin 5) : r i ≤ B := by
      fin_cases i
      · exact aUpper
      · exact bUpper
      · exact cUpper
      · exact capped
      · exact hB
    have hf (i : Fin 2) : C₂ < f i := by
      fin_cases i
      · exact fast₂
      · exact fast₂.trans_le (ordered (by decide))
    obtain ⟨t,ht,slow,fast⟩ := append₂ r f hrl hru hf
    obtain ⟨hw,hp⟩ := pin ht
    refine Or.inl ⟨t,hw,hp,(slow 0).le,(slow 1).le,(slow 2).le,fun i => ?_⟩
    fin_cases i
    · exact (slow 3).le
    · exact (fast 0).le
    · exact (fast 1).le
  by_cases fast₁ : C₁ < v 2
  · let r : Fin 5 → ℝ := ![a,b,c,v 0,v 1]
    have hrl (i : Fin 5) : 1 ≤ r i := by
      fin_cases i
      · exact aLower
      · exact bLower
      · exact cLower
      · exact vLower 0
      · exact vLower 1
    have hru (i : Fin 5) : r i ≤ B₂ := by
      fin_cases i
      · exact aUpper.trans hB₂
      · exact bUpper.trans hB₂
      · exact cUpper.trans hB₂
      · exact capped.trans hB₂
      · exact (le_of_not_gt fast₂).trans (le_max_right _ _)
    obtain ⟨t,ht,slow,fast⟩ := append₁ r (fun _ => v 2) hrl hru (fun _ => fast₁)
    obtain ⟨hw,hp⟩ := pin ht
    refine Or.inl ⟨t,hw,hp,(slow 0).le,(slow 1).le,(slow 2).le,fun i => ?_⟩
    fin_cases i
    · exact (slow 3).le
    · exact (slow 4).le
    · exact (fast 0).le
  exact Or.inr (Or.inr (Or.inr ((le_of_not_gt fast₁).trans (le_max_right _ _))))

#print axioms complete_tail_dispatch

end Fresh.FiniteRelations
