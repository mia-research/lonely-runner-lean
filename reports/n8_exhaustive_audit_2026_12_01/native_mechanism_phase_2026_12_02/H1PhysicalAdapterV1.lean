import Fresh.Cascade
import H1HullClearanceV4

/-! A small physical adapter for the report-only H1 hull endpoint theorem.
The report directory is supplied as a module path by the isolated checker.
This file imports no BandNoCarve/FilterAssembly campaign modules. -/
namespace N8Review.H1PhysicalAdapter

open Fresh Fresh.Cascade

/-- An explicit normalized-disparity image identification is required. It is
not inferred from the H1 hull or from a stored-domain membership claim. -/
theorem physical_isolation_and_cascadeFixes_of_hull
    {v : Fin 8 → ℝ} (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ}
    (hm : Fresh.IsDmin v k m) {g : Fin 7 → ℝ}
    (hg : N8Review.H1Hull.Hull g)
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k)) :
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ 7 ∧
      Fresh.IsolatedAt v k (R / (8 * m)) ∧
      Fresh.Isolation v k ∧
      Fresh.CascadeFixes (Fresh.disparitySet v k) (1 / (8 * m)) := by
  have hmpos : 0 < m := Fresh.Cascade.disparitySet_pos hv k m hm.1
  obtain ⟨R, hRlo, hRhi, hclear⟩ := N8Review.H1Hull.hull_clear_point hg
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRlo
  have htime : 0 < R / (8 * m) := div_pos hRpos (mul_pos (by norm_num) hmpos)
  have hlonely : Fresh.Cascade.LonelyAt (Fresh.disparitySet v k) (R / (8 * m)) := by
    intro d hd
    have hmem : d / m ∈ Finset.univ.image g := by
      rw [himage]
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    obtain ⟨i, -, hgi⟩ := Finset.mem_image.mp hmem
    have hscale : d * (R / (8 * m)) = g i * (R / 8) := by
      calc
        d * (R / (8 * m)) = (d / m) * (R / 8) := by field_simp [hmpos.ne']; ring
        _ = g i * (R / 8) := by rw [← hgi]
    rw [← hscale]
    exact hclear i
  have hIsolated : Fresh.IsolatedAt v k (R / (8 * m)) :=
    (Fresh.Cascade.isolatedAt_iff_lonelyAt v k (R / (8 * m))).mpr hlonely
  have hIsolation : Fresh.Isolation v k := ⟨R / (8 * m), htime, hIsolated⟩
  have hCascadeFixes : Fresh.CascadeFixes (Fresh.disparitySet v k) (1 / (8 * m)) :=
    (Fresh.Cascade.cascadeFixes_iff_isolation hv hm).mp hIsolation
  exact ⟨R, hRlo, hRhi, hIsolated, hIsolation, hCascadeFixes⟩

#print axioms physical_isolation_and_cascadeFixes_of_hull

end N8Review.H1PhysicalAdapter
