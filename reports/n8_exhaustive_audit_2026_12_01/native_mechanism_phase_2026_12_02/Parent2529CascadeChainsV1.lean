import Fresh.Cascade

/-! Finite composition adapters for the already-proved named handovers
of this one parent. Each theorem uses the actual native `cascadeSeq`
and `CascadeFixes`; these are local proof-composition lemmas, not a
global move-budget claim. -/

namespace N8Review.Parent2529CascadeChains
open Fresh Fresh.Cascade

private theorem seq_succ (ds : Finset ℝ) (t0 : ℝ) (n : ℕ) :
    cascadeSeq ds t0 (n+1) = step ds (cascadeSeq ds t0 n) := by
  unfold cascadeSeq
  rw [Function.iterate_succ_apply']

theorem fixes_after_zero_moves {ds : Finset ℝ} {t0 : ℝ}
    (hfix : step ds t0 = t0) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨0, ?_⟩⟩
  rw [seq_succ]
  simp [cascadeSeq_zero, hfix]

theorem fixes_after_one_move {ds : Finset ℝ} {t0 t1 : ℝ}
    (h0 : step ds t0 = t1) (hfix : step ds t1 = t1) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨1, ?_⟩⟩
  have h1 : cascadeSeq ds t0 1 = t1 := by
    rw [seq_succ]
    simp [cascadeSeq_zero, h0]
  calc
    cascadeSeq ds t0 (1+1) = step ds (cascadeSeq ds t0 1) := seq_succ ds t0 1
    _ = step ds t1 := congrArg (step ds) h1
    _ = t1 := hfix
    _ = cascadeSeq ds t0 1 := h1.symm

theorem fixes_after_two_moves {ds : Finset ℝ} {t0 t1 t2 : ℝ}
    (h0 : step ds t0 = t1) (h1 : step ds t1 = t2)
    (hfix : step ds t2 = t2) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨2, ?_⟩⟩
  have h1' : cascadeSeq ds t0 1 = t1 := by
    rw [seq_succ]
    simp [cascadeSeq_zero, h0]
  have h2' : cascadeSeq ds t0 2 = t2 := by
    rw [seq_succ, h1']
    exact h1
  calc
    cascadeSeq ds t0 (2+1) = step ds (cascadeSeq ds t0 2) := seq_succ ds t0 2
    _ = step ds t2 := congrArg (step ds) h2'
    _ = t2 := hfix
    _ = cascadeSeq ds t0 2 := h2'.symm

theorem fixes_after_three_moves {ds : Finset ℝ} {t0 t1 t2 t3 : ℝ}
    (h0 : step ds t0 = t1) (h1 : step ds t1 = t2) (h2 : step ds t2 = t3)
    (hfix : step ds t3 = t3) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨3, ?_⟩⟩
  have h1' : cascadeSeq ds t0 1 = t1 := by
    rw [seq_succ]
    simp [cascadeSeq_zero, h0]
  have h2' : cascadeSeq ds t0 2 = t2 := by
    rw [seq_succ, h1']
    exact h1
  have h3' : cascadeSeq ds t0 3 = t3 := by
    rw [seq_succ, h2']
    exact h2
  calc
    cascadeSeq ds t0 (3+1) = step ds (cascadeSeq ds t0 3) := seq_succ ds t0 3
    _ = step ds t3 := congrArg (step ds) h3'
    _ = t3 := hfix
    _ = cascadeSeq ds t0 3 := h3'.symm

theorem fixes_after_four_moves {ds : Finset ℝ} {t0 t1 t2 t3 t4 : ℝ}
    (h0 : step ds t0 = t1) (h1 : step ds t1 = t2) (h2 : step ds t2 = t3)
    (h3 : step ds t3 = t4) (hfix : step ds t4 = t4) : CascadeFixes ds t0 := by
  refine ⟨cascadeSeq ds t0, cascadeSeq_zero ds t0, cascadeSeq_isMove ds t0, ⟨4, ?_⟩⟩
  have h1' : cascadeSeq ds t0 1 = t1 := by
    rw [seq_succ]
    simp [cascadeSeq_zero, h0]
  have h2' : cascadeSeq ds t0 2 = t2 := by
    rw [seq_succ, h1']
    exact h1
  have h3' : cascadeSeq ds t0 3 = t3 := by
    rw [seq_succ, h2']
    exact h2
  have h4' : cascadeSeq ds t0 4 = t4 := by
    rw [seq_succ, h3']
    exact h3
  calc
    cascadeSeq ds t0 (4+1) = step ds (cascadeSeq ds t0 4) := seq_succ ds t0 4
    _ = step ds t4 := congrArg (step ds) h4'
    _ = t4 := hfix
    _ = cascadeSeq ds t0 4 := h4'.symm

#print axioms fixes_after_zero_moves
#print axioms fixes_after_one_move
#print axioms fixes_after_two_moves
#print axioms fixes_after_three_moves
#print axioms fixes_after_four_moves

end N8Review.Parent2529CascadeChains
