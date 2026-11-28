import Fresh.BandComp

/-!
# X24 row core: the row structure and its certificate bridge (the scale-out of the
X24 (23,25) tranche, E983 item 3 / the pilot `Fresh/X24Pilot.lean`)

The hX24 slot of `Fresh.BandComp.lean` is conclusion-level:
`∀ gs, BandRange gs → BandSorted gs → 23 ≤ gs 6 ∧ gs 6 < 25 → BandCertData5T gs ∨
BandSideWindowV gs`.  Under the E832 floor-cell convention the slot's range is exactly
the D = 1 root boxes with `k 6 ∈ {23, 24}` (179,010 roots).  This file defines the ROW
record (one exact uniform-lap certificate per row: kind 0 = `BandFixedR0` with
`R₀ = pN/pD ∈ [1,7]`, kind 1 = `BandW1` with `S = pN/pD ∈ [9,15]`), the integer row
condition `rowOK` and its Bool mirror `rowOKB` (the `Fresh.BandReplayBulkCore` pattern),
and the bridge `x24row_cert : rowOK row → (∀ i, rowLo row i ≤ g i ∧ g i ≤ rowHi row i) →
BandCertData5T g`.

The rows' validity regions are the depth-free per-reading boxes
`[(8 j_i + 1)/p, (8 j_i + 7)/p]`; the pinned reading `ρ₁ = 1` is carried by the kind
(the kind bound is exactly ρ₁'s own gap membership at the point face `[1, 1]`).
Nothing existing is edited.
-/

namespace Fresh.X24Tranche

open Fresh.BandNoCarve

/-- One X24 row: depth `D`, the cells `k1..k6` of ρ₂..ρ₇ at that depth, the exact
certificate point `p = pN/pD`, the kind (0 = W0 / fixed-R0, 1 = W1), and the
per-reading laps `j1..j6` of ρ₂..ρ₇. -/
structure X24Row where
  D : ℕ
  k1 : ℤ
  k2 : ℤ
  k3 : ℤ
  k4 : ℤ
  k5 : ℤ
  k6 : ℤ
  pN : ℤ
  pD : ℤ
  kind : ℕ
  j1 : ℤ
  j2 : ℤ
  j3 : ℤ
  j4 : ℤ
  j5 : ℤ
  j6 : ℤ

/-- The row's seven cell tuple in Lean index order; index 0 carries `D` (the ρ₁ = 1
cell at depth `D`) but the pinned faces stay the point 1 (see `rowLo`/`rowHi`). -/
def rowK (row : X24Row) : Fin 7 → ℤ :=
  ![(row.D : ℤ), row.k1, row.k2, row.k3, row.k4, row.k5, row.k6]

/-- The row's cell laps: index 0 is the placeholder `0` (never read — `cellOK` is used
only at indices 1..6); indices 1..6 are the recorded laps.  For kind 0 this function IS
the `FixedClearCert` lap function (`j 0 = 0`: ρ₁ = 1 in the first gap `[1,7]`). -/
def rowJc (row : X24Row) : Fin 7 → ℤ :=
  ![0, row.j1, row.j2, row.j3, row.j4, row.j5, row.j6]

/-- The row's seven laps for the kind-1 certificate (`j 0 = 1`: ρ₁ = 1 in the second
gap `[9, 15]` at `S ∈ [9, 15]`); indices 1..6 agree with `rowJc`. -/
def rowJ1 (row : X24Row) : Fin 7 → ℤ :=
  ![1, row.j1, row.j2, row.j3, row.j4, row.j5, row.j6]

/-- The row's lower faces: `k_i/D` per cell reading; ρ₁ pinned to the single point 1. -/
noncomputable def rowLo (row : X24Row) : Fin 7 → ℝ :=
  fun i => if i = 0 then (1 : ℝ) else ((rowK row i : ℤ) : ℝ) / ((row.D : ℕ) : ℝ)

/-- The row's upper faces: `(k_i+1)/D` per cell reading; ρ₁ pinned to the point 1. -/
noncomputable def rowHi (row : X24Row) : Fin 7 → ℝ :=
  fun i => if i = 0 then (1 : ℝ) else (((rowK row i : ℤ) + 1 : ℤ) : ℝ) / ((row.D : ℕ) : ℝ)

/-- The per-cell integer condition: the scaled face inequalities
`(8 j_i + 1) · pD · D ≤ pN · k_i` and `pN · (k_i + 1) ≤ (8 j_i + 7) · pD · D`. -/
def cellOK (row : X24Row) (i : Fin 7) : Prop :=
  ((8 * rowJc row i + 1 : ℤ)) * (row.pD * row.D) ≤ row.pN * rowK row i ∧
    row.pN * (rowK row i + 1) ≤ ((8 * rowJc row i + 7 : ℤ)) * (row.pD * row.D)

/-- The Bool mirror of `cellOK` (the per-row `decide` target). -/
def cellOKB (row : X24Row) (i : Fin 7) : Bool :=
  ((8 * rowJc row i + 1 : ℤ)) * (row.pD * row.D) ≤ row.pN * rowK row i &&
    row.pN * (rowK row i + 1) ≤ ((8 * rowJc row i + 7 : ℤ)) * (row.pD * row.D)

/-- **The row certificate condition** (exact integer form): `0 < D`, `0 < pD`, the kind
bound (ρ₁'s own gap membership at the point face: kind 0 = `p ∈ [1,7]`, kind 1 =
`p ∈ [9,15]`), and the per-cell conditions at indices 1..6. -/
def rowOK (row : X24Row) : Prop :=
  0 < row.D ∧ 0 < row.pD ∧ row.kind ≤ 1 ∧
  (row.kind ≠ 0 ∨ (row.pD ≤ row.pN ∧ row.pN ≤ 7 * row.pD)) ∧
  (row.kind ≠ 1 ∨ (9 * row.pD ≤ row.pN ∧ row.pN ≤ 15 * row.pD)) ∧
  cellOK row 1 ∧ cellOK row 2 ∧ cellOK row 3 ∧ cellOK row 4 ∧ cellOK row 5 ∧
    cellOK row 6

/-- The computable row condition (the per-chunk `decide` target; the Bool mirror of
`rowOK` — the `Fresh.BandReplayBulkCore.rowOKB` pattern). -/
def rowOKB (row : X24Row) : Bool :=
  0 < row.D && 0 < row.pD && row.kind ≤ 1 &&
  (row.kind ≠ 0 || (row.pD ≤ row.pN && row.pN ≤ 7 * row.pD)) &&
  (row.kind ≠ 1 || (9 * row.pD ≤ row.pN && row.pN ≤ 15 * row.pD)) &&
  cellOKB row ⟨1, by norm_num⟩ && cellOKB row ⟨2, by norm_num⟩ &&
  cellOKB row ⟨3, by norm_num⟩ && cellOKB row ⟨4, by norm_num⟩ &&
  cellOKB row ⟨5, by norm_num⟩ && cellOKB row ⟨6, by norm_num⟩

/-- The Bool/Prop bridge for the cell condition at a fixed index. -/
theorem cellOKB_iff (row : X24Row) (i : Fin 7) : cellOKB row i = true ↔ cellOK row i := by
  simp only [cellOKB, Bool.and_eq_true, decide_eq_true_eq, cellOK]

#print axioms cellOKB_iff

/-- The Bool/Prop bridge for the row condition: the two shapes are the SAME 11-fold
conjunction (the kind clauses written in the `∨` form on both sides). -/
theorem rowOKB_iff (row : X24Row) : rowOKB row = true ↔ rowOK row := by
  simp only [rowOKB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, rowOK, cellOKB_iff]
  tauto

#print axioms rowOKB_iff

/-- The cell condition at an index `≠ 0`, reassembled from the six conjuncts of
`rowOK` (indices 1..6 in order). -/
theorem cellOK_of_rowOK (row : X24Row) (h : rowOK row) {i : Fin 7} (hi0 : i ≠ 0) :
    cellOK row i := by
  obtain ⟨-, -, -, -, -, h2, h3, h4, h5, h6, h7⟩ := h
  fin_cases i
  · exact absurd rfl hi0
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

#print axioms cellOK_of_rowOK

/-! ## The face lemma and the gap-transport helpers (uniform in the cell index) -/

/-- The row's lower face is at most its upper face (ρ₁'s point face included). -/
theorem rowLo_le_rowHi (row : X24Row) (hD : 0 < row.D) (i : Fin 7) :
    rowLo row i ≤ rowHi row i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [rowLo, rowHi]
  · have hk : rowK row i ≤ rowK row i + 1 := by omega
    have hD' : (0 : ℝ) ≤ (row.D : ℕ) := by exact_mod_cast hD.le
    have hle : ((rowK row i : ℤ) : ℝ) ≤ (((rowK row i : ℤ) + 1 : ℤ) : ℝ) := by
      exact_mod_cast hk
    simp only [rowLo, rowHi]
    rw [if_neg hi0, if_neg hi0]
    exact div_le_div_of_nonneg_right hle hD'

#print axioms rowLo_le_rowHi

/-- The gap-transport, lower side: the row's integer cell condition puts the certificate
point `p` times the reading's LOWER face at least `(8 j_i + 1)`. -/
theorem hgap_lo {row : X24Row} {i : Fin 7} (hpD : 0 < row.pD) (hD : 0 < row.D)
    (hcell : cellOK row i) (hi0 : i ≠ 0) :
    (8 : ℝ) * (rowJc row i : ℤ) + 1 ≤
      ((row.pN : ℝ) / (row.pD : ℝ)) * (rowLo row i) := by
  have hb : (0 : ℝ) < (row.pD : ℝ) := by exact_mod_cast hpD
  have hpos : (0 : ℝ) < (row.pD : ℝ) * ((row.D : ℕ) : ℝ) :=
    mul_pos hb (by exact_mod_cast hD)
  obtain ⟨h1, h2⟩ := hcell
  have hd : ((row.D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  simp only [rowLo]
  rw [if_neg hi0]
  have hrw : ((row.pN : ℝ) / (row.pD : ℝ)) * (((rowK row i : ℤ) : ℝ) / ((row.D : ℕ) : ℝ))
      = (row.pN : ℝ) * (rowK row i : ℤ) / ((row.pD : ℝ) * ((row.D : ℕ) : ℝ)) := by
    field_simp
  rw [hrw, le_div_iff₀ hpos]
  exact_mod_cast h1

/-- The gap-transport, upper side: the certificate point `p` times the UPPER face is at
most `(8 j_i + 7)`. -/
theorem hgap_hi {row : X24Row} {i : Fin 7} (hpD : 0 < row.pD) (hD : 0 < row.D)
    (hcell : cellOK row i) (hi0 : i ≠ 0) :
    ((row.pN : ℝ) / (row.pD : ℝ)) * (rowHi row i) ≤
      (8 : ℝ) * (rowJc row i : ℤ) + 7 := by
  have hb : (0 : ℝ) < (row.pD : ℝ) := by exact_mod_cast hpD
  have hpos : (0 : ℝ) < (row.pD : ℝ) * ((row.D : ℕ) : ℝ) :=
    mul_pos hb (by exact_mod_cast hD)
  obtain ⟨h1, h2⟩ := hcell
  have hd : ((row.D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  simp only [rowHi]
  rw [if_neg hi0]
  have hrw : ((row.pN : ℝ) / (row.pD : ℝ)) *
      (((((rowK row i : ℤ) + 1 : ℤ)) : ℝ) / ((row.D : ℕ) : ℝ))
      = (row.pN : ℝ) * (((rowK row i : ℤ) + 1 : ℤ)) / ((row.pD : ℝ) * ((row.D : ℕ) : ℝ)) := by
    field_simp
  rw [hrw, div_le_iff₀ hpos]
  exact_mod_cast h2

#print axioms hgap_lo
#print axioms hgap_hi

/-- At indices `≥ 1` the kind-1 lap function agrees with the cell lap function. -/
theorem rowJ1_eq_rowJc (row : X24Row) {i : Fin 7} (hi0 : i ≠ 0) :
    rowJ1 row i = rowJc row i := by
  fin_cases i
  · exact absurd rfl hi0
  all_goals simp [rowJ1, rowJc]

#print axioms rowJ1_eq_rowJc

/-! ## The row certificate bridge -/

/-- **The row certificate bridge**: a row satisfying `rowOK` certifies every arrangement
in its faces — schema class 1 (`BandFixedR0`) for kind 0, schema class 5 (`BandW1`) for
kind 1 — as a `BandCertData5T` disjunct (the hX24 slot's conclusion shape). -/
theorem x24row_cert (row : X24Row) (hrow : rowOK row) {g : Fin 7 → ℝ}
    (hbox : ∀ i, rowLo row i ≤ g i ∧ g i ≤ rowHi row i) :
    Fresh.BandNoCarve.BandCertData5T g := by
  obtain ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hrow
  have hrow' : rowOK row := ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩
  by_cases hk : row.kind = 0
  · -- kind 0: BandFixedR0 with R₀ = p
    have h0b : row.pD ≤ row.pN ∧ row.pN ≤ 7 * row.pD := by
      rcases h0 with hne | hbnds
      · exact absurd hk hne
      · exact hbnds
    have hb : (0 : ℝ) < (row.pD : ℝ) := by exact_mod_cast hpD
    have hpn0 : (0 : ℤ) ≤ row.pN := by omega
    have hSp : (0 : ℝ) ≤ (row.pN : ℝ) / (row.pD : ℝ) := by
      have h1 : (0 : ℝ) ≤ (row.pN : ℝ) := by exact_mod_cast hpn0
      have h2 : (0 : ℝ) ≤ (row.pD : ℝ) := by exact_mod_cast hpD.le
      exact div_nonneg h1 h2
    have hpin : g 0 = 1 := by
      have ha := (hbox 0).1
      have hbv := (hbox 0).2
      simp [rowLo, rowHi] at ha hbv
      exact le_antisymm hbv ha
    refine Or.inl ⟨⟨rowLo row, rowHi row, (row.pN : ℝ) / (row.pD : ℝ), rowJc row,
      ?_, ?_, ?_, ?_⟩, hbox⟩
    · -- hR₁ : 1 ≤ R₀
      rw [le_div_iff₀ hb, one_mul]
      exact_mod_cast h0b.1
    · -- hR₇ : R₀ ≤ 7
      rw [div_le_iff₀ hb]
      exact_mod_cast h0b.2
    · -- hface
      intro i
      exact rowLo_le_rowHi row hD i
    · -- hgap
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        simp [rowJc, rowLo, rowHi]
        constructor
        · rw [le_div_iff₀ hb, one_mul]
          exact_mod_cast h0b.1
        · rw [div_le_iff₀ hb]
          exact_mod_cast h0b.2
      · obtain ⟨hcell1, hcell2⟩ := cellOK_of_rowOK row hrow' hi0
        refine ⟨?_, ?_⟩ <;> push_cast
        · exact hgap_lo hpD hD ⟨hcell1, hcell2⟩ hi0
        · exact hgap_hi hpD hD ⟨hcell1, hcell2⟩ hi0
  · -- kind 1: BandW1 with S = p
    have hk1 : row.kind = 1 := by omega
    have h1b : 9 * row.pD ≤ row.pN ∧ row.pN ≤ 15 * row.pD := by
      rcases h1 with hne | hbnds
      · exact absurd hk1 hne
      · exact hbnds
    have hb : (0 : ℝ) < (row.pD : ℝ) := by exact_mod_cast hpD
    have hpn0 : (0 : ℤ) ≤ row.pN := by omega
    have hSp : (0 : ℝ) ≤ (row.pN : ℝ) / (row.pD : ℝ) := by
      have h1 : (0 : ℝ) ≤ (row.pN : ℝ) := by exact_mod_cast hpn0
      have h2 : (0 : ℝ) ≤ (row.pD : ℝ) := by exact_mod_cast hpD.le
      exact div_nonneg h1 h2
    have hpin : g 0 = 1 := by
      have ha := (hbox 0).1
      have hbv := (hbox 0).2
      simp [rowLo, rowHi] at ha hbv
      exact le_antisymm hbv ha
    obtain ⟨h9, h15⟩ : (9 : ℝ) ≤ (row.pN : ℝ) / (row.pD : ℝ) ∧
        (row.pN : ℝ) / (row.pD : ℝ) ≤ (15 : ℝ) := by
      constructor
      · rw [le_div_iff₀ hb]
        exact_mod_cast h1b.1
      · rw [div_le_iff₀ hb]
        exact_mod_cast h1b.2
    refine Or.inr (Or.inr (Or.inr ⟨(row.pN : ℝ) / (row.pD : ℝ), h9, h15, fun i => ?_⟩))
    by_cases hi0 : i = 0
    · subst hi0
      rw [hpin]
      simp [rowJ1, rowLo, rowHi]
      exact ⟨1, by norm_num; exact Set.mem_Icc.mpr ⟨h9, h15⟩⟩
    · obtain ⟨hcell1, hcell2⟩ := cellOK_of_rowOK row hrow' hi0
      have hlo := hgap_lo hpD hD ⟨hcell1, hcell2⟩ hi0
      have hhi := hgap_hi hpD hD ⟨hcell1, hcell2⟩ hi0
      refine ⟨rowJc row i, ?_, ?_⟩
      · push_cast
        linarith [hlo, hhi, mul_le_mul_of_nonneg_right (hbox i).1 hSp,
          mul_le_mul_of_nonneg_right (hbox i).2 hSp]
      · push_cast
        linarith [hlo, hhi, mul_le_mul_of_nonneg_right (hbox i).1 hSp,
          mul_le_mul_of_nonneg_right (hbox i).2 hSp]

#print axioms x24row_cert

end Fresh.X24Tranche
