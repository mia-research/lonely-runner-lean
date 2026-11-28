import Fresh.X24RowCore

/-!
# X24 params core: the range-form of the row certificates (the tier-1 scale-out)

The tier-1 covering of the X24 (23,25) tranche (`x24_rootcover_v1.jsonl`: 12,671
distinct uniform-lap certificates over the 142,231 W0-certifiable roots of the 179,010
slot roots, plus the 233 leaf-dump payload regions) is emitted as PARAMS records: one
`X24Params` per certificate, carrying the depth `D`, the exact point `p = pN/pD`, the
kind, the laps, and the per-reading CELL RANGES `[rlo i, rhi i]` — every cell tuple in
the range product satisfies the row's integer conditions (`paramsOK`, decided per
chunk), so ONE parametric theorem (`x24cert_of_params`) covers every arrangement whose
floor-cells (at the params' own depth) lie in the range product.  Nothing existing is
edited.
-/

namespace Fresh.X24Tranche

open Fresh.BandNoCarve

/-- One tier-1 params record: depth `D`, the exact certificate point `p = pN/pD`, the
kind, the laps, and the per-reading cell ranges `[rlo i, rhi i]` (indices 1..6; index 0
is the pinned ρ₁ = 1 reading, carried by the kind). -/
structure X24Params where
  D : ℕ
  pN : ℤ
  pD : ℤ
  kind : ℕ
  j1 : ℤ
  j2 : ℤ
  j3 : ℤ
  j4 : ℤ
  j5 : ℤ
  j6 : ℤ
  rlo1 : ℤ
  rhi1 : ℤ
  rlo2 : ℤ
  rhi2 : ℤ
  rlo3 : ℤ
  rhi3 : ℤ
  rlo4 : ℤ
  rhi4 : ℤ
  rlo5 : ℤ
  rhi5 : ℤ
  rlo6 : ℤ
  rhi6 : ℤ

/-- The params' lap function (index 0 the placeholder; used at indices 1..6). -/
def prJ (pr : X24Params) : Fin 7 → ℤ :=
  ![0, pr.j1, pr.j2, pr.j3, pr.j4, pr.j5, pr.j6]

/-- The params' lower cell ranges. -/
def prLo (pr : X24Params) : Fin 7 → ℤ :=
  ![0, pr.rlo1, pr.rlo2, pr.rlo3, pr.rlo4, pr.rlo5, pr.rlo6]

/-- The params' upper cell ranges. -/
def prHi (pr : X24Params) : Fin 7 → ℤ :=
  ![0, pr.rhi1, pr.rhi2, pr.rhi3, pr.rhi4, pr.rhi5, pr.rhi6]

/-- The per-reading range condition: the cell-range endpoints satisfy the row's integer
face inequalities at the range's own extremes (every cell inside the range does too,
by monotonicity in `k`). -/
def rangeOK (pr : X24Params) (i : Fin 7) : Prop :=
  ((8 * prJ pr i + 1 : ℤ)) * (pr.pD * pr.D) ≤ pr.pN * prLo pr i ∧
    pr.pN * (prHi pr i + 1) ≤ ((8 * prJ pr i + 7 : ℤ)) * (pr.pD * pr.D)

/-- The Bool mirror of `rangeOK`. -/
def rangeOKB (pr : X24Params) (i : Fin 7) : Bool :=
  ((8 * prJ pr i + 1 : ℤ)) * (pr.pD * pr.D) ≤ pr.pN * prLo pr i &&
    pr.pN * (prHi pr i + 1) ≤ ((8 * prJ pr i + 7 : ℤ)) * (pr.pD * pr.D)

/-- **The params condition** (exact integer form): `0 < D`, `0 < pD`, the kind bound
(ρ₁'s own gap membership at the point face), and the range conditions at indices
1..6. -/
def paramsOK (pr : X24Params) : Prop :=
  0 < pr.D ∧ 0 < pr.pD ∧ pr.kind ≤ 1 ∧
  (pr.kind ≠ 0 ∨ (pr.pD ≤ pr.pN ∧ pr.pN ≤ 7 * pr.pD)) ∧
  (pr.kind ≠ 1 ∨ (9 * pr.pD ≤ pr.pN ∧ pr.pN ≤ 15 * pr.pD)) ∧
  rangeOK pr 1 ∧ rangeOK pr 2 ∧ rangeOK pr 3 ∧ rangeOK pr 4 ∧ rangeOK pr 5 ∧
    rangeOK pr 6

/-- The Bool mirror of `paramsOK` (the per-chunk `decide` target). -/
def paramsOKB (pr : X24Params) : Bool :=
  0 < pr.D && 0 < pr.pD && pr.kind ≤ 1 &&
  (pr.kind ≠ 0 || (pr.pD ≤ pr.pN && pr.pN ≤ 7 * pr.pD)) &&
  (pr.kind ≠ 1 || (9 * pr.pD ≤ pr.pN && pr.pN ≤ 15 * pr.pD)) &&
  rangeOKB pr ⟨1, by norm_num⟩ && rangeOKB pr ⟨2, by norm_num⟩ &&
  rangeOKB pr ⟨3, by norm_num⟩ && rangeOKB pr ⟨4, by norm_num⟩ &&
  rangeOKB pr ⟨5, by norm_num⟩ && rangeOKB pr ⟨6, by norm_num⟩

/-- The Bool/Prop bridge for the range condition at a fixed index. -/
theorem rangeOKB_iff (pr : X24Params) (i : Fin 7) : rangeOKB pr i = true ↔ rangeOK pr i := by
  simp only [rangeOKB, Bool.and_eq_true, decide_eq_true_eq, rangeOK]

#print axioms rangeOKB_iff

/-- The Bool/Prop bridge, forward: the decide-discharged table gives `paramsOK`. -/
theorem paramsOK_of_paramsOKB (pr : X24Params) (h : paramsOKB pr = true) : paramsOK pr := by
  simp only [paramsOKB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold paramsOK
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    (rangeOKB_iff pr ⟨1, by norm_num⟩).mp h.1.1.1.1.1.2,
    (rangeOKB_iff pr ⟨2, by norm_num⟩).mp h.1.1.1.1.2,
    (rangeOKB_iff pr ⟨3, by norm_num⟩).mp h.1.1.1.2,
    (rangeOKB_iff pr ⟨4, by norm_num⟩).mp h.1.1.2,
    (rangeOKB_iff pr ⟨5, by norm_num⟩).mp h.1.2,
    (rangeOKB_iff pr ⟨6, by norm_num⟩).mp h.2⟩

#print axioms paramsOK_of_paramsOKB

/-- The Bool/Prop bridge, reverse: `paramsOK` gives the decide-discharged table form. -/
theorem paramsOKB_of_paramsOK (pr : X24Params) (h : paramsOK pr) : paramsOKB pr = true := by
  obtain ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp [paramsOKB, decide_eq_true_eq, rangeOKB_iff, hD, hpD, hkind, h0, h1,
        h2, h3, h4, h5, h6, h7]

/-- The row built from a params record and a cell tuple in its ranges. -/
def rowOfParams (pr : X24Params) (k : Fin 7 → ℤ) : X24Row :=
  { D := pr.D, k1 := k 1, k2 := k 2, k3 := k 3, k4 := k 4, k5 := k 5, k6 := k 6,
    pN := pr.pN, pD := pr.pD, kind := pr.kind,
    j1 := pr.j1, j2 := pr.j2, j3 := pr.j3, j4 := pr.j4, j5 := pr.j5, j6 := pr.j6 }

/-- The params-row's cell tuple agrees with `k` at every index `≠ 0`. -/
theorem rowK_rowOfParams (pr : X24Params) (k : Fin 7 → ℤ) {i : Fin 7} (hi0 : i ≠ 0) :
    rowK (rowOfParams pr k) i = k i := by
  simp only [rowK, rowOfParams]
  fin_cases i
  · exact absurd rfl hi0
  all_goals simp [prLo]

#print axioms rowK_rowOfParams

/-- The params-row's lap function agrees with `prJ`. -/
theorem rowJc_rowOfParams (pr : X24Params) (k : Fin 7 → ℤ) :
    rowJc (rowOfParams pr k) = prJ pr := rfl

#print axioms rowJc_rowOfParams

/-- The range condition at index `i ≠ 0`, reassembled from `paramsOK`. -/
theorem rangeOK_of_paramsOK (pr : X24Params) (hpOK : paramsOK pr) {j : Fin 7}
    (hj : j ≠ 0) : rangeOK pr j := by
  obtain ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hpOK
  fin_cases j
  · exact absurd rfl hj
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

#print axioms rangeOK_of_paramsOK

/-- The cell condition of the params-row at index `i ≠ 0`, from the range membership
and the params' range condition (monotonicity in `k` at the fixed point `p`). -/
theorem cellOK_of_ranges (pr : X24Params) (hpOK : paramsOK pr) {k : Fin 7 → ℤ}
    (hmem : ∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) {i : Fin 7}
    (hi0 : i ≠ 0) :
    cellOK (rowOfParams pr k) i := by
  obtain ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hpOK
  have hpN0 : (0 : ℤ) ≤ pr.pN := by
    rcases Nat.eq_zero_or_pos pr.kind with hk | hk
    · rcases h0 with hne | hb
      · exact absurd hk hne
      · omega
    · have hk1 : pr.kind = 1 := by omega
      rcases h1 with hne | hb
      · exact absurd hk1 hne
      · omega
  obtain ⟨hc1, hc2⟩ := rangeOK_of_paramsOK pr ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5,
    h6, h7⟩ hi0
  have hstep1 : (pr.pN : ℤ) * prLo pr i ≤ (pr.pN : ℤ) * k i := by
    obtain ⟨hm1, hm2⟩ := hmem i hi0
    exact mul_le_mul_of_nonneg_left hm1 hpN0
  have hstep2 : (pr.pN : ℤ) * (k i + 1) ≤ (pr.pN : ℤ) * (prHi pr i + 1) := by
    obtain ⟨hm1, hm2⟩ := hmem i hi0
    have hmono : k i + 1 ≤ prHi pr i + 1 := by omega
    exact mul_le_mul_of_nonneg_left hmono hpN0
  have hJc := rowJc_rowOfParams pr k
  have hKk := rowK_rowOfParams pr k hi0
  unfold cellOK
  rw [hJc, hKk]
  exact ⟨le_trans hc1 hstep1, le_trans hstep2 hc2⟩

#print axioms cellOK_of_ranges

/-- The faces of the params-row at the cell tuple `k` (the boxed arrangement's
hypothesis shape, at the params' own depth): the pinned ρ₁ = 1 face plus the six cell
faces. -/
def paramsFaces (pr : X24Params) (k : Fin 7 → ℤ) (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧ ∀ i : Fin 7, i ≠ 0 →
    ((k i : ℤ) : ℝ) / ((pr.D : ℕ) : ℝ) ≤ g i ∧
      g i ≤ (((k i : ℤ) + 1 : ℤ) : ℝ) / ((pr.D : ℕ) : ℝ)

/-- **The parametric certificate**: a params record satisfying `paramsOK`, a cell tuple
in its ranges, and an arrangement boxed at the tuple's faces (the params' depth) give
`BandCertData5T` — the hX24 slot's conclusion shape for every arrangement in the range
product. -/
theorem x24cert_of_params (pr : X24Params) (hpOK : paramsOK pr) (k : Fin 7 → ℤ)
    (hmem : ∀ i : Fin 7, i ≠ 0 → prLo pr i ≤ k i ∧ k i ≤ prHi pr i) {g : Fin 7 → ℝ}
    (hbox : paramsFaces pr k g) :
    Fresh.BandNoCarve.BandCertData5T g := by
  have hD : 0 < (rowOfParams pr k).D := hpOK.1
  have hrow : rowOK (rowOfParams pr k) := by
    obtain ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hpOK
    have hpOK' : paramsOK pr := ⟨hD, hpD, hkind, h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hD, hpD, hkind, h0, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
    · exact cellOK_of_ranges pr hpOK' hmem (by decide)
  obtain ⟨hp0, hcellfaces⟩ := hbox
  have hbox' : ∀ i, rowLo (rowOfParams pr k) i ≤ g i ∧ g i ≤ rowHi (rowOfParams pr k) i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      rw [hp0]
      simp [rowLo, rowHi]
    · obtain ⟨hf1, hf2⟩ := hcellfaces i hi0
      constructor
      · have hlo : rowLo (rowOfParams pr k) i
          = ((k i : ℤ) : ℝ) / ((pr.D : ℕ) : ℝ) := by
          simp only [rowLo]
          rw [if_neg hi0, rowK_rowOfParams pr k hi0]
          rfl
        rw [hlo]
        exact hf1
      · have hhi : rowHi (rowOfParams pr k) i
          = (((k i : ℤ) + 1 : ℤ) : ℝ) / ((pr.D : ℕ) : ℝ) := by
          simp only [rowHi]
          rw [if_neg hi0, rowK_rowOfParams pr k hi0]
          rfl
        rw [hhi]
        exact hf2
  exact x24row_cert (rowOfParams pr k) hrow hbox'

#print axioms x24cert_of_params

end Fresh.X24Tranche
