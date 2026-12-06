import Fresh.NearKernelPilot

/-!
# Near-kernel line reduction (2026-12-06)

The near-kernel route's named next gap (assessment §3 component 3, dependency step 4 of
`experiments/n8/nearkernel_assessment_v1.md`): from a `NearKernelTypeLoc` hypothesis on the
`n = 5` packet — the kernel of a bounded integer 4-row table is a *line* containing a
positive representative `w` of the reading vector `v` within the sup-norm tube `E` —
extract the **positive primitive integer direction** `p` of that line, together with the
scale `c > 0` reproducing the kernel point, so the tube transfers verbatim:
`‖v - c • (p : ℝ)‖ ≤ E`.

Consumption chain: the recovered route's packet implications
(`GlobalTailAssembly.classical_tail_obligations_suffice`, replayed with named slots in
`Fresh.NearKernelPilot.packet_suffices`) receive `NearKernelTypeLoc N₅ E₅ (g 2, …, g 6)`;
their remaining mathematics is the catalogue classification of the line's direction
(assessment component 4), which enumerates primitive positive integer kernel vectors of
the 4-row table.  This file supplies exactly the interface that classification consumes:

* `line_direction_pos_primitive` — existence: `(A, p, u, c)` with `p` positive primitive
  integer, `u` the kernel point, `u = c • (p : ℝ)`, `0 < c`, `‖v - u‖ ≤ E`;
* `pos_primitive_unique` — uniqueness of the primitive positive direction (classification
  well-definedness: each kernel line carries exactly one catalogue label).

The mathematics is normalization only.  The rational kernel point exists by rank-nullity
over `ℚ` (the four integer rows bound the `ℚ`-rank by `4 < 5`, so no field-extension
lemma is needed); it is scaled to an integer vector by the product of denominators,
sign-normalized against the positive representative, and divided by its entry gcd
(`Finset.gcd`) to primitivity.  Proportionality of `w` against the rational point uses
the line hypothesis (`finrank … = 1`).
-/

open scoped BigOperators

namespace Fresh.NearKernelLineReduction

open Fresh.NearKernelPilot

/-- Primitivity of an integer vector: its only common divisors are the units. -/
def Primitive (p : Fin 5 → ℤ) : Prop :=
  ∀ d : ℤ, (∀ i, d ∣ p i) → d = 1 ∨ d = -1

/-- Entrywise reading of `evaluateLoc` (as in recovered `FiniteKernels.evaluate_apply`). -/
theorem evaluateLoc_apply {n : ℕ} (rows : Fin 4 → Fin n → ℤ) (v : Fin n → ℝ) (i : Fin 4) :
    evaluateLoc rows v i = ∑ j, ((rows i j : ℤ) : ℝ) * v j := rfl

/-- The same evaluation over `ℚ`, used to produce the rational kernel point. -/
def qEval (rows : Fin 4 → Fin 5 → ℤ) : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  Matrix.mulVecLin fun i j => ((rows i j : ℤ) : ℚ)

theorem qEval_apply (rows : Fin 4 → Fin 5 → ℤ) (z : Fin 5 → ℚ) (i : Fin 4) :
    qEval rows z i = ∑ j, ((rows i j : ℤ) : ℚ) * z j := rfl

private theorem natAbs_toNat_eq {a : ℤ} (ha : 0 < a) : a.natAbs = a.toNat := by
  have h1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha)
  have h2 : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha)
  exact Int.ofNat.inj (h2.trans h1.symm)

/-! ## The line-reduction engine -/

/-- **Line reduction (engine).**  If the kernel of an integer 4-row system on `Fin 5 → ℝ`
is a line and contains a positive representative `w` of `v` within the sup-norm tube `E`,
then that line has a positive primitive integer direction `p`, and the representative is
the scaling `w = c • (p : ℝ)` of it by some `c > 0` — so the tube is carried verbatim:
`‖v - c • (p : ℝ)‖ ≤ E`. -/
theorem kernel_line_direction (rows : Fin 4 → Fin 5 → ℤ) (v w : Fin 5 → ℝ) (E : ℝ)
    (hw : w ∈ LinearMap.ker (evaluateLoc rows))
    (hpos : ∀ i, 0 < w i) (htube : ‖v - w‖ ≤ E)
    (hline : Module.finrank ℝ (LinearMap.ker (evaluateLoc rows)) = 1) :
    ∃ p : Fin 5 → ℤ, ∃ c : ℝ, (∀ i, 0 < p i) ∧ Primitive p ∧
      (fun i => ((p i : ℤ) : ℝ)) ∈ LinearMap.ker (evaluateLoc rows) ∧
      0 < c ∧ w = c • (fun i => ((p i : ℤ) : ℝ)) ∧
      ‖v - c • (fun i => ((p i : ℤ) : ℝ))‖ ≤ E := by
  classical
  -- ### Step 1: a nonzero rational kernel point (rank-nullity over ℚ; rank ≤ 4 < 5)
  have hr4 : Module.finrank ℚ (LinearMap.range (qEval rows)) ≤ 4 := by
    have hmono := Submodule.finrank_mono
      (le_top : LinearMap.range (qEval rows) ≤ (⊤ : Submodule ℚ (Fin 4 → ℚ)))
    rw [finrank_top, Module.finrank_fin_fun] at hmono
    exact hmono
  have hsum := LinearMap.finrank_range_add_finrank_ker (qEval rows)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨z, hzker, hz0⟩ : ∃ z, z ∈ LinearMap.ker (qEval rows) ∧ z ≠ 0 := by
    by_contra hcon
    have hkerbot : LinearMap.ker (qEval rows) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx => by
        by_contra hx0; exact hcon ⟨x, hx, hx0⟩
    rw [hkerbot] at hsum
    rw [finrank_bot] at hsum
    linarith
  -- ### Step 2: it is a real kernel point of the same integer rows
  have hzreal : (fun j => ((z j : ℚ) : ℝ)) ∈ LinearMap.ker (evaluateLoc rows) := by
    rw [LinearMap.mem_ker]
    funext i
    simp only [Pi.zero_apply]
    rw [evaluateLoc_apply]
    have hqi0 := congrFun (LinearMap.mem_ker.mp hzker) i
    simp only [Pi.zero_apply] at hqi0
    rw [qEval_apply] at hqi0
    have hcast : (((∑ j, ((rows i j : ℤ) : ℚ) * z j : ℚ) : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by
      rw [hqi0, Rat.cast_zero]
    rw [Rat.cast_sum] at hcast
    simpa [Rat.cast_intCast, Rat.cast_mul] using hcast
  -- ### Step 3: the line hypothesis proportionalizes w against the rational point
  have hzr0 : (fun j => ((z j : ℚ) : ℝ)) ≠ 0 := by
    intro h0
    refine hz0 (funext fun j => ?_)
    exact Rat.cast_injective (by simpa using congrFun h0 j)
  have hkerEq : LinearMap.ker (evaluateLoc rows) =
      Submodule.span ℝ {(fun j => ((z j : ℚ) : ℝ))} :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem (fun j => ((z j : ℚ) : ℝ)) _).mpr hzreal)
      (by rw [finrank_span_singleton hzr0, hline])).symm
  obtain ⟨t, htw⟩ : ∃ t : ℝ, ∀ j, w j = t * ((z j : ℚ) : ℝ) := by
    have hwspan : w ∈ Submodule.span ℝ {(fun j => ((z j : ℚ) : ℝ))} := by
      rw [← hkerEq]; exact hw
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwspan
    refine ⟨r, fun j => ?_⟩
    rw [← hr]; simp
  have hwne : w ≠ 0 := by
    intro h0
    have h1 := hpos (⟨0, by norm_num⟩ : Fin 5)
    rw [h0] at h1
    simp at h1
  have ht0 : t ≠ 0 := by
    intro h0
    apply hwne
    funext j
    simp only [Pi.zero_apply]
    rw [htw j, h0, zero_mul]
  have hzrwt : ∀ j, ((z j : ℚ) : ℝ) = w j / t := by
    intro j
    rw [htw j, mul_comm]
    exact (mul_div_cancel_right₀ _ ht0).symm
  -- ### Step 4: clear denominators; sign-normalize against w; divide by the entry gcd
  set P : ℕ := ∏ j, (z j).den with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun j _ => (z j).den_pos
  have hPdiv : ∀ j, (P / (z j).den) * (z j).den = P := by
    intro j
    have hdvd : (z j).den ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rw [mul_comm]
    exact Nat.mul_div_cancel' hdvd
  set m : Fin 5 → ℤ := fun j => ((P / (z j).den : ℕ) : ℤ) * (z j).num with hmdef
  have hmreal : ∀ j, ((m j : ℤ) : ℝ) = ((z j : ℚ) : ℝ) * ((P : ℕ) : ℝ) := by
    intro j
    have hd : (((z j).den : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (z j).den_pos.ne'
    have hPdivQ : ((P / (z j).den : ℕ) : ℝ) * (((z j).den : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (hPdiv j)
      simpa using h
    have hzsplit : ((z j : ℚ) : ℝ) = (((z j).num : ℤ) : ℝ) / (((z j).den : ℕ) : ℝ) := by
      conv_lhs => rw [← Rat.num_div_den (z j)]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [hmdef]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hzsplit, div_mul_eq_mul_div, eq_div_iff hd, ← hPdivQ]
    ring
  set s : ℤ := if 0 < t then 1 else -1 with hsdef
  have hss : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    by_cases h : 0 < t
    · rw [hsdef, if_pos h]; norm_num
    · rw [hsdef, if_neg h]; norm_num
  have hstpos : (0 : ℝ) < ((s : ℤ) : ℝ) * t := by
    by_cases h : 0 < t
    · rw [hsdef, if_pos h]; norm_num; exact h
    · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht0
      rw [hsdef, if_neg h]; norm_num; linarith
  set m' : Fin 5 → ℤ := fun j => s * m j with hm'def
  have hmjreal : ∀ j, ((m j : ℤ) : ℝ) * t = w j * ((P : ℕ) : ℝ) := by
    intro j
    rw [hmreal j, hzrwt j]
    field_simp [ht0]
  have hm'pos : ∀ j, 0 < m' j := by
    intro j
    have h1 : ((m' j : ℤ) : ℝ) = ((s : ℤ) : ℝ) * ((m j : ℤ) : ℝ) := by
      rw [hm'def]; push_cast; ring
    have hwPpos : (0 : ℝ) < w j * ((P : ℕ) : ℝ) :=
      mul_pos (hpos j) (by exact_mod_cast hPpos)
    have h2 : ((s : ℤ) : ℝ) * ((m j : ℤ) : ℝ) * (((s : ℤ) : ℝ) * t)
        = ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) * (((m j : ℤ) : ℝ) * t) := by ring
    have hprod : (0 : ℝ) < ((m' j : ℤ) : ℝ) * (((s : ℤ) : ℝ) * t) := by
      rw [h1, h2, hss, one_mul, hmjreal j]
      exact hwPpos
    exact Int.cast_pos.mp ((mul_pos_iff_of_pos_right hstpos).mp hprod)
  set GN : ℕ := Finset.gcd Finset.univ (fun j => (m' j).toNat) with hGNdef
  have hGNpos : 0 < GN := by
    rcases Nat.eq_zero_or_pos GN with h | h
    · exfalso
      have hd0 : GN ∣ (m' ⟨0, by norm_num⟩).toNat := Finset.gcd_dvd (Finset.mem_univ _)
      rw [h] at hd0
      have hd1 : (m' ⟨0, by norm_num⟩).toNat = 0 := Nat.eq_zero_of_zero_dvd hd0
      have h2 := hm'pos (⟨0, by norm_num⟩ : Fin 5)
      have h3 : (m' ⟨0, by norm_num⟩ : ℤ) = (((m' ⟨0, by norm_num⟩).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg (le_of_lt h2)).symm
      rw [hd1, Nat.cast_zero] at h3
      exact absurd h3 h2.ne'
    · exact h
  have hGNdvd : ∀ j, ((GN : ℕ) : ℤ) ∣ m' j := by
    intro j
    have h1 : GN ∣ (m' j).toNat := Finset.gcd_dvd (Finset.mem_univ j)
    obtain ⟨k, hk⟩ := h1
    refine ⟨(k : ℤ), ?_⟩
    rw [← Int.toNat_of_nonneg (le_of_lt (hm'pos j)), hk]
    push_cast
    ring
  set p : Fin 5 → ℤ := fun j => m' j / ((GN : ℕ) : ℤ) with hpdef
  set c : ℝ := t * ((GN : ℕ) : ℝ) / (((s : ℤ) : ℝ) * ((P : ℕ) : ℝ)) with hcdef
  have hpeq : ∀ j, m' j = ((GN : ℕ) : ℤ) * p j := by
    intro j
    simp only [hpdef]
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (hGNdvd j)).symm
  have hppos : ∀ j, 0 < p j := by
    intro j
    have hgne : ((GN : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hGNpos.ne'
    by_contra hle
    push Not at hle
    have hprod : ((GN : ℕ) : ℤ) * p j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hGNpos.le) hle
    have heq := hpeq j
    have hmp := hm'pos j
    linarith
  have hprim : Primitive p := by
    intro d hd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hd
      obtain ⟨k, hk⟩ := hd (⟨0, by norm_num⟩ : Fin 5)
      rw [zero_mul] at hk
      exact absurd hk (hppos _).ne'
    have hd' : ∀ j, d ∣ m' j := by
      intro j
      obtain ⟨k, hk⟩ := hd j
      refine ⟨((GN : ℕ) : ℤ) * k, ?_⟩
      rw [hpeq j, hk]
      ring
    have hcommon : ∀ j, d * ((GN : ℕ) : ℤ) ∣ m' j := by
      intro j
      obtain ⟨k, hk⟩ := hd j
      refine ⟨k, ?_⟩
      rw [hpeq j, hk]
      ring
    have hnat : (d * ((GN : ℕ) : ℤ)).natAbs ∣ GN := by
      refine Finset.dvd_gcd fun j _ => ?_
      have h1 := Int.natAbs_dvd_natAbs.mpr (hcommon j)
      rw [natAbs_toNat_eq (hm'pos j)] at h1
      exact h1
    have hgne : ((GN : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hGNpos.ne'
    obtain ⟨e, he⟩ := hnat
    have habs : (d * ((GN : ℕ) : ℤ)).natAbs = d.natAbs * GN := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have heZ' : ((GN : ℕ) : ℤ) = ((d.natAbs : ℕ) : ℤ) * ((GN : ℕ) : ℤ) * (e : ℤ) := by
      have h1 := he
      rw [habs] at h1
      have h2 := congrArg ((↑) : ℕ → ℤ) h1
      simp only [Nat.cast_mul] at h2
      exact h2.trans (by ring)
    have hcanc : d.natAbs * (e : ℤ) = 1 := by
      refine mul_right_cancel₀ hgne ?_
      rw [one_mul]
      conv_rhs => rw [heZ']
      ring
    have hdvd1 : d ∣ 1 := Int.natAbs_dvd (a := d) (b := 1) |>.mp ⟨(e : ℤ), hcanc.symm⟩
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdvd1) with h | h
    · left; exact h
    · right; exact h
  -- ### Step 5: the scale, the kernel membership, the tube
  have hs0 : ((s : ℤ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hss
    norm_num at hss
  have hPPne : ((s : ℤ) : ℝ) * ((P : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero hs0 (by exact_mod_cast hPpos.ne')
  have hcpos : 0 < c := by
    by_cases h : 0 < t
    · rw [hcdef, hsdef, if_pos h, Int.cast_one, one_mul]
      exact div_pos (mul_pos h (Nat.cast_pos.mpr hGNpos)) (Nat.cast_pos.mpr hPpos)
    · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht0
      rw [hcdef, hsdef, if_neg h]
      push_cast
      have h2 : ↑t * ((GN : ℕ) : ℝ) / ((-1 : ℝ) * ((P : ℕ) : ℝ)) =
          (-t) * ((GN : ℕ) : ℝ) / ((P : ℕ) : ℝ) := by
        field_simp
      rw [h2]
      exact div_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hGNpos))
        (Nat.cast_pos.mpr hPpos)
  have hpvecj : ∀ j, ((p j : ℤ) : ℝ) =
      (((s : ℤ) : ℝ) * ((P : ℕ) : ℝ) / ((GN : ℕ) : ℝ)) * ((z j : ℚ) : ℝ) := by
    intro j
    have h1 : ((p j : ℤ) : ℝ) = ((m' j : ℤ) : ℝ) / ((GN : ℕ) : ℝ) := by
      rw [eq_div_iff (by exact_mod_cast hGNpos.ne')]
      rw [hpeq j]
      push_cast
      ring
    have h2 : ((m' j : ℤ) : ℝ) = ((s : ℤ) : ℝ) * ((m j : ℤ) : ℝ) := by
      rw [hm'def]; push_cast; ring
    rw [h1, h2, hmreal j, hzrwt j]
    field_simp [ht0, hPPne, Nat.cast_ne_zero.mpr hGNpos.ne']
  have hw_eq : w = c • (fun i => ((p i : ℤ) : ℝ)) := by
    funext j
    rw [hcdef, Pi.smul_apply, smul_eq_mul, hpvecj j, hzrwt j]
    field_simp [ht0, hPPne, Nat.cast_ne_zero.mpr hGNpos.ne']
  have hpker : (fun i => ((p i : ℤ) : ℝ)) ∈ LinearMap.ker (evaluateLoc rows) := by
    refine LinearMap.mem_ker.mpr ?_
    have h0 := LinearMap.mem_ker.mp hw
    rw [hw_eq, LinearMap.map_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hcpos.ne'
  refine ⟨p, c, hppos, hprim, hpker, hcpos, hw_eq, ?_⟩
  simpa only [hw_eq] using htube

/-! ## The packet consumption shape -/

/-- **The line-reduction lemma (the named gap).**  A near-kernel hypothesis on the
`Fin 5` packet — kernel a line, positive representative within the sup-norm tube —
yields the catalogue table `A`, the *positive primitive integer direction* `p` of the
line, the kernel point `u` it reproduces, and the scale `c > 0` with `u = c • (p : ℝ)`
and `‖v - u‖ ≤ E`.  This is the interface the downstream catalogue classification
(assessment component 4) consumes: it enumerates primitive positive integer kernel
vectors of `A`, and this lemma guarantees the true line is among them. -/
theorem line_direction_pos_primitive {N : ℕ} {E : ℝ} {v : Fin 5 → ℝ}
    (h : NearKernelTypeLoc N E v) :
    ∃ (A : RowTableLoc 5 4 N) (p : Fin 5 → ℤ) (u : Fin 5 → ℝ) (c : ℝ),
      (∀ i, 0 < p i) ∧ Primitive p ∧
      (fun i => ((p i : ℤ) : ℝ)) ∈ LinearMap.ker (evaluateLoc (tableRowsLoc A)) ∧
      u ∈ LinearMap.ker (evaluateLoc (tableRowsLoc A)) ∧
      0 < c ∧ u = c • (fun i => ((p i : ℤ) : ℝ)) ∧ ‖v - u‖ ≤ E := by
  obtain ⟨A, w, hw, htube, hpos, hrank⟩ := h
  have hline : Module.finrank ℝ (LinearMap.ker (evaluateLoc (tableRowsLoc A))) = 1 := by
    rw [hrank]
  obtain ⟨p, c, hp, hprim, hpker, hc, hw_eq, htube'⟩ :=
    kernel_line_direction (tableRowsLoc A) v w E hw hpos htube hline
  exact ⟨A, p, w, c, hp, hprim, hpker, hw, hc, hw_eq, htube⟩

/-! ## Uniqueness of the primitive positive direction (classification well-definedness) -/

/-- The primitive positive integer direction of a line is unique: two positive primitive
integer vectors that are real multiples of each other are equal.  This makes the
downstream catalogue classification well-defined — each kernel line carries exactly one
catalogue label. -/
theorem pos_primitive_unique {p q : Fin 5 → ℤ}
    (hp : ∀ i, 0 < p i) (hprim : Primitive p)
    (hq : ∀ i, 0 < q i) (hprimq : Primitive q)
    (ht : ∃ t : ℝ, (fun i => ((p i : ℤ) : ℝ)) = t • (fun i => ((q i : ℤ) : ℝ))) :
    p = q := by
  obtain ⟨t, htpq⟩ := ht
  set i0 : Fin 5 := ⟨0, by norm_num⟩ with hi0def
  have hq0pos : (0 : ℝ) < ((q i0 : ℤ) : ℝ) := by exact_mod_cast hq i0
  have hp0pos : (0 : ℝ) < ((p i0 : ℤ) : ℝ) := by exact_mod_cast hp i0
  have hqne : ((q i0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (hq i0).ne'
  have h1 : ((p i0 : ℤ) : ℝ) = t * ((q i0 : ℤ) : ℝ) := by
    have h := congrFun htpq i0
    simpa using h
  have hdiv : ((p i0 : ℤ) : ℝ) / ((q i0 : ℤ) : ℝ) = t := by
    rw [h1, mul_div_cancel_right₀ _ hqne]
  have htpos : 0 < t := by
    have h := div_pos hp0pos hq0pos
    rwa [hdiv] at h
  -- the scale is rational: r := p i0 / q i0
  set r : ℚ := ((p i0 : ℤ) : ℚ) / ((q i0 : ℤ) : ℚ) with hrdef
  have hrr : ((r : ℚ) : ℝ) = t := by
    rw [hrdef, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, hdiv]
  have hrat : ∀ i, ((p i : ℤ) : ℚ) = r * ((q i : ℤ) : ℚ) := by
    intro i
    have h2 : ((p i : ℤ) : ℝ) = t * ((q i : ℤ) : ℝ) := by
      have h := congrFun htpq i
      simpa using h
    refine Rat.cast_injective (α := ℝ) ?_
    rw [Rat.cast_intCast, h2, ← hrr, Rat.cast_mul, Rat.cast_intCast]
  -- the cross-multiplied integer equation
  have hzeq : ∀ i, r.num * (q i : ℤ) = (r.den : ℤ) * (p i : ℤ) := by
    intro i
    have h4 := hrat i
    rw [← Rat.num_div_den r] at h4
    field_simp [r.den_nz] at h4
    have h5 : (r.num : ℚ) * ((q i : ℤ) : ℚ) = ((r.den : ℕ) : ℚ) * ((p i : ℤ) : ℚ) := by
      rw [h4.symm]; ring
    exact_mod_cast h5
  -- the denominator is 1 (a nontrivial denominator would prime-divide every q i)
  have hd1 : r.den = 1 := by
    by_contra hne
    have h1lt : 1 < r.den :=
      lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr r.den_pos.ne') (Ne.symm hne)
    set ℓ := r.den.minFac with hℓdef
    have hprime : ℓ.Prime := Nat.minFac_prime (fun hc => hne hc)
    have hdvd : ℓ ∣ r.den := Nat.minFac_dvd r.den
    have hnot : ¬ ℓ ∣ r.num.natAbs := by
      intro hdd
      have h2 := Nat.dvd_gcd hdd hdvd
      have h3 : (r.num.natAbs).gcd r.den = 1 := r.reduced
      rw [h3, Nat.dvd_one] at h2
      exact hprime.ne_one h2
    -- the ℕ-level cross-multiplication (absolute values, all factors positive)
    have hnat : ∀ i, r.num.natAbs * (q i).natAbs = r.den * (p i).natAbs := by
      intro i
      have h5 := congrArg Int.natAbs (hzeq i)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h5
      exact h5
    have hEuclid : ∀ i, ((ℓ : ℕ) : ℤ) ∣ q i := by
      intro i
      have h6 := Int.natCast_dvd_natCast.mpr
        (Nat.Coprime.dvd_of_dvd_mul_right (hprime.coprime_iff_not_dvd.mpr hnot)
          (by have hd1' : ℓ ∣ r.den * (p i).natAbs := dvd_mul_of_dvd_left hdvd _
              rw [← hnat i, mul_comm] at hd1'
              exact hd1'))
      rwa [Int.natAbs_of_nonneg (le_of_lt (hq i))] at h6
    rcases hprimq ((ℓ : ℕ) : ℤ) hEuclid with hc | hc
    · exact hprime.ne_one (by exact_mod_cast hc)
    · exfalso
      have hpos : (0 : ℤ) ≤ ((ℓ : ℕ) : ℤ) := by exact_mod_cast (Nat.zero_le ℓ)
      omega
  -- so the scale is the integer r.num, a positive common divisor of p
  have hreq : r = ((r.num : ℤ) : ℚ) := by
    have h9 := Rat.num_div_den r
    rw [hd1, Nat.cast_one, div_one] at h9
    exact h9.symm
  have hpk : ∀ i, p i = r.num * q i := by
    intro i
    have h6 := hrat i
    rw [hreq] at h6
    exact_mod_cast h6
  have hnumpos : 0 < r.num := by
    have hcast : ((r.num : ℤ) : ℝ) = t := by
      rw [← Rat.cast_intCast, ← hreq, hrr]
    rw [← Int.cast_pos (R := ℝ), hcast]
    exact htpos
  rcases hprim r.num (fun i => ⟨q i, hpk i⟩) with h | h
  · exact funext fun i => by rw [hpk i, h]; simp
  · exfalso
    rw [h] at hnumpos
    norm_num at hnumpos

#print axioms kernel_line_direction
#print axioms line_direction_pos_primitive
#print axioms pos_primitive_unique

end Fresh.NearKernelLineReduction
