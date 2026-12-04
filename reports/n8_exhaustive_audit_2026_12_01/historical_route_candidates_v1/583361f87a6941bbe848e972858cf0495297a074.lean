import Fresh.Cascade

set_option maxRecDepth 4096

namespace Fresh.FiniteRelations

open scoped BigOperators
open Set

noncomputable def character (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I)

private theorem character_add (x y : ℝ) :
    character (x+y) = character x * character y := by
  simp [character, add_mul, Complex.exp_add]

private theorem character_norm (x : ℝ) : ‖character x‖ = 1 := by
  simp [character, Complex.norm_exp]

private theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | insert i s hi ih => simp [hi, character_add, ih]

private theorem character_pow (x : ℝ) (n : ℕ) :
    character (n*x) = character x ^ n := by
  induction n with
  | zero => simp [character]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, character_add, ih, pow_succ]

noncomputable def bump (x : ℝ) : ℝ :=
  ((1 - Real.cos (2 * Real.pi * x))/2)^32

def indices := Finset.range 65

noncomputable def weight (j : ℕ) : ℝ :=
  (Nat.choose 64 j : ℝ) / 4^32

noncomputable def coeff (j : ℕ) : ℂ :=
  (weight j : ℂ) * (-1 : ℂ)^j

private theorem bump_expansion (x : ℝ) :
    (bump x : ℂ) = ∑ j ∈ indices, coeff j *
      character (2 * Real.pi * x * ((j : ℝ)-32)) := by
  let z := 2 * Real.pi * x
  have hcos : (Real.cos z : ℂ) = (character z + character (-z))/2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 2
    simp [character, mul_comm]
  have hbase : ((1 : ℂ) - (Real.cos z : ℂ))/2 =
      character (-z) * ((1 - character z)^2 / 4) * (-1) := by
    rw [hcos]
    have hz : character (-z)*character z = 1 := by
      rw [← character_add, neg_add_cancel]
      simp [character]
    linear_combination (character z - 2)/4 * hz
  change ((((1 - Real.cos z)/2)^32 : ℝ) : ℂ) = _
  push_cast
  rw [← Complex.ofReal_cos, hbase]
  simp only [mul_pow, div_pow, ← pow_mul]
  norm_num only [show (2:ℕ)*32 = 64 by decide, show (-1:ℂ)^32 = 1 by norm_num, mul_one]
  rw [show (1 - character z)^64 = ((-character z) + 1)^64 by congr 1; ring, add_pow]
  simp only [one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (-character z)^j = (-1:ℂ)^j * character ((j:ℝ)*z) := by
    rw [character_pow, ← mul_pow]
    simp
  have hcomb : character ((32:ℝ)*(-z))*character ((j:ℝ)*z) =
      character (z*((j:ℝ)-32)) := by
    rw [← character_add]
    congr 1
    ring
  simp only [hj, ← character_pow (-z) 32]
  unfold coeff weight
  push_cast
  change _ = _ * character (z*((j:ℝ)-32))
  norm_num only [show (4:ℂ)^32 = 18446744073709551616 by norm_num]
  rw [← hcomb]
  ring

private theorem weight_sum : ∑ j ∈ indices, weight j = 1 := by
  simp only [indices, weight, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  norm_num


private theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := by
  unfold bump
  exact pow_nonneg (by linarith [Real.cos_le_one (2*Real.pi*x)]) _

private theorem bump_le_one (x : ℝ) : bump x ≤ 1 := by
  unfold bump
  exact pow_le_one₀ (by linarith [Real.cos_le_one (2*Real.pi*x)])
    (by linarith [Real.neg_one_le_cos (2*Real.pi*x)])

private theorem bump_bad_sixth {x : ℝ} (h : distInt x ≤ 1/6) :
    bump x ≤ (1/4:ℝ)^32 := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1/6 := h
  have hc : Real.cos (2*Real.pi*x) = Real.cos (2*Real.pi*y) := by
    rw [show 2*Real.pi*x = 2*Real.pi*y + (round x : ℝ)*(2*Real.pi) by dsimp [y]; ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have harg : |Real.pi*y| ≤ Real.pi/6 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hs : |Real.sin (Real.pi*y)| ≤ 1/2 := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (harg.trans (by linarith [Real.pi_pos])),
      ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg (Real.pi*y),Real.pi_pos],
        harg.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ harg
  unfold bump
  rw [hc, show 2*Real.pi*y = 2*(Real.pi*y) by ring, Real.cos_two_mul']
  have hsq := sq_le_sq.mpr (show |Real.sin (Real.pi*y)| ≤ |(1/2:ℝ)| by simpa using hs)
  apply pow_le_pow_left₀
  · linarith [sq_nonneg (Real.sin (Real.pi*y)), Real.sin_sq_add_cos_sq (Real.pi*y)]
  · linarith [Real.sin_sq_add_cos_sq (Real.pi*y)]

private theorem bump_bad {x : ℝ} (h : distInt x ≤ 1/8) : bump x ≤ (1/4:ℝ)^32 :=
  bump_bad_sixth (h.trans (by norm_num))

private theorem character_integral_bound {a b f : ℝ} (hf : f ≠ 0) :
    ‖∫ t in a..b, character (2*Real.pi*f*t)‖ ≤ 1/|f| := by
  let c : ℂ := (↑(2*Real.pi*f) : ℂ) * Complex.I
  have hn : ‖c‖ = 2*Real.pi*|f| := by
    simp [c, abs_of_pos Real.pi_pos]
  have hcn : c ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    positivity
  have he (t : ℝ) : character (2*Real.pi*f*t) = Complex.exp (c*t) := by
    simp only [character, c, Complex.ofReal_mul]
    ring_nf
  simp_rw [he]
  rw [integral_exp_mul_complex hcn, norm_div, hn]
  have hnum : ‖Complex.exp (c * b) - Complex.exp (c * a)‖ ≤ 2 := by
    rw [← he, ← he]
    simpa only [character_norm, one_add_one_eq_two] using
      norm_sub_le (character (2*Real.pi*f*b)) (character (2*Real.pi*f*a))
  have hfpos : 0 < |f| := abs_pos.mpr hf
  apply (div_le_div_iff₀ (by positivity) hfpos).2
  nlinarith [mul_le_mul_of_nonneg_right hnum hfpos.le, Real.pi_gt_three]

/-- Deleting modes with frequency at least `D` costs at most `1/D`
in the interval integral when the sum of their absolute coefficients is
at most one. This estimate applies to any finite Fourier expansion. -/
theorem spectral_tail_bound {ι : Type*} (modes : Finset ι) (A : ι → ℂ)
    (f : ι → ℝ) {a b D : ℝ} (hD : 0 < D)
    (ha : ∑ i ∈ modes, ‖A i‖ ≤ 1)
    (hf : ∀ i ∈ modes, D ≤ |f i|) :
    ‖∑ i ∈ modes, A i * (∫ t in a..b, character (2*Real.pi*f i*t))‖ ≤ 1/D := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ modes, ‖A i‖*(1/D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hp : 0 < |f i| := hD.trans_le (hf i hi)
      exact (character_integral_bound (abs_pos.mp hp)).trans
        (one_div_le_one_div_of_le hD (hf i hi))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) ha

/-- Frequency separation bounds the error of retaining a specified
subset of modes. The retained modes can have arbitrary frequencies. -/
theorem projected_integral_error {ι : Type*} [DecidableEq ι]
    (modes retained : Finset ι) (A : ι → ℂ) (f : ι → ℝ) {a b D : ℝ}
    (hr : retained ⊆ modes) (hD : 0 < D)
    (ha : ∑ i ∈ modes, ‖A i‖ ≤ 1)
    (hf : ∀ i ∈ modes \ retained, D ≤ |f i|) :
    ‖(∫ t in a..b, ∑ i ∈ modes, A i * character (2*Real.pi*f i*t)) -
      (∫ t in a..b, ∑ i ∈ retained, A i * character (2*Real.pi*f i*t))‖ ≤ 1/D := by
  have hint (i : ι) : IntervalIntegrable
      (fun t => A i * character (2*Real.pi*f i*t)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    unfold character
    fun_prop
  let term (i : ι) := A i * (∫ t in a..b, character (2*Real.pi*f i*t))
  have integrate (S : Finset ι) :
      (∫ t in a..b, ∑ i ∈ S, A i * character (2*Real.pi*f i*t)) = ∑ i ∈ S, term i := by
    rw [intervalIntegral.integral_finset_sum (fun i _ => hint i)]
    apply Finset.sum_congr rfl
    intro i _
    exact intervalIntegral.integral_const_mul (A i) (fun t => character (2*Real.pi*f i*t))
  rw [integrate modes, integrate retained]
  have hs : (∑ i ∈ modes \ retained, term i) + (∑ i ∈ retained, term i) =
      ∑ i ∈ modes, term i := Finset.sum_sdiff hr
  rw [show (∑ i ∈ modes, term i) - (∑ i ∈ retained, term i) =
      ∑ i ∈ modes \ retained, term i by linear_combination -hs]
  apply spectral_tail_bound _ A f hD _ hf
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun i _ _ => norm_nonneg (A i))).trans ha

abbrev Mode (n : ℕ) := Fin n → Fin 65

noncomputable def amplitude {n : ℕ} (m : Mode n) : ℂ :=
  ∏ i, coeff (m i).val

def center (n : ℕ) : Mode n := fun _ => 32

def row {n : ℕ} (m : Mode n) : Fin n → ℤ := fun i => (m i).val - 32

def frequency {n : ℕ} (m : Mode n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, (row m i : ℝ) * v i

private theorem weight_sum_fin : ∑ j : Fin 65, weight j.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact weight_sum

private theorem amplitude_norm_sum (n : ℕ) :
    ∑ m : Mode n, ‖amplitude m‖ = 1 := by
  have hnorm (j : ℕ) : ‖coeff j‖ = weight j := by
    have hp : 0 ≤ weight j := by unfold weight; positivity
    simp [coeff, norm_pow, abs_of_nonneg hp]
  simp only [amplitude, norm_prod, hnorm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin 65) => weight j.val)]
  simp [weight_sum_fin]

private theorem center_amplitude (n : ℕ) :
    amplitude (center n) = ((weight 32)^n : ℝ) := by
  simp [amplitude, center, coeff, Finset.prod_const]
  norm_num

private theorem product_expansion {n : ℕ} (v x : Fin n → ℝ) (t : ℝ) :
    ((∏ i, bump (v i*t+x i) : ℝ) : ℂ) =
      ∑ m : Mode n, (amplitude m * character (2*Real.pi*frequency m x)) *
        character (2*Real.pi*frequency m v*t) := by
  push_cast
  have hex (i : Fin n) := bump_expansion (v i*t+x i)
  simp only [indices, ← Fin.sum_univ_eq_sum_range] at hex
  simp_rw [hex, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.prod_mul_distrib, ← character_sum]
  unfold amplitude
  rw [mul_assoc, ← character_add]
  congr 2
  unfold frequency row
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every obstruction on a bounded time interval forces a nonzero integer
relation with small coefficients and a bounded error. Initial phases are arbitrary. -/
theorem clear_or_short_relation {n : ℕ} (hn : n ≤ 7) (v x : Fin n → ℝ)
    {a b : ℝ} (hab : a < b) :
    (∃ t ∈ Icc a b, ∀ i, (1/8:ℝ) < distInt (v i*t+x i)) ∨
      ∃ m : Mode n, m ≠ center n ∧ |frequency m v| ≤ (10:ℝ)^9/(b-a) := by
  classical
  by_contra! hnclear
  let F : ℝ → ℂ := fun t => ((∏ i, bump (v i*t+x i) : ℝ) : ℂ)
  let A : Mode n → ℂ := fun m => amplitude m * character (2*Real.pi*frequency m x)
  let J : Mode n → ℂ := fun m => ∫ t in a..b, character (2*Real.pi*frequency m v*t)
  have hlen : 0 < b-a := sub_pos.mpr hab
  have hF : Continuous F := by unfold F bump; fun_prop
  have hnorm (m : Mode n) : ‖A m‖ = ‖amplitude m‖ := by simp [A, character_norm]
  have hphase (m : Mode n) :
      IntervalIntegrable (fun t => A m * character (2*Real.pi*frequency m v*t))
        MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    unfold character
    fun_prop
  have hfint : (∫ t in a..b, F t) = ∑ m, A m * J m := by
    rw [show F = (fun t => ∑ m, A m * character (2*Real.pi*frequency m v*t)) by
      funext t
      exact product_expansion v x t]
    rw [intervalIntegral.integral_finset_sum (fun m _ => hphase m)]
    apply Finset.sum_congr rfl
    intro m _
    exact intervalIntegral.integral_const_mul (A m) (fun t => character (2*Real.pi*frequency m v*t))
  have hFsmall : ‖∫ t in a..b, F t‖ ≤ (b-a)*(1/4:ℝ)^32 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
    rw [← smul_eq_mul, ← intervalIntegral.integral_const (c := (1/4:ℝ)^32)]
    apply intervalIntegral.integral_mono_on hab.le (hF.norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t ht
    obtain ⟨i,hi⟩ := hnclear.1 t ht
    rw [show ‖F t‖ = ∏ j, bump (v j*t+x j) by
      simp only [F, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (Finset.prod_nonneg fun j _ => bump_nonneg _)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => bump (v j*t+x j)) (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (bump_nonneg _) (Finset.prod_le_one
      (fun j _ => bump_nonneg _) (fun j _ => bump_le_one _))).trans (bump_bad hi)
  have herror : ‖∑ m ∈ Finset.univ.erase (center n), A m * J m‖ ≤ (b-a)/(10:ℝ)^9 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ m ∈ Finset.univ.erase (center n), ‖amplitude m‖ * ((b-a)/(10:ℝ)^9) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul, hnorm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hm' := hnclear.2 m (Finset.mem_erase.mp hm).1
        have hpos : 0 < |frequency m v| := by
          exact (show 0 < (10:ℝ)^9/(b-a) by positivity).trans hm'
        apply (character_integral_bound (abs_pos.mp hpos)).trans
        apply (div_le_div_iff₀ hpos (by positivity)).2
        simpa only [one_mul, mul_comm (b-a)] using ((div_lt_iff₀ hlen).mp hm').le
      _ ≤ ∑ m : Mode n, ‖amplitude m‖ * ((b-a)/(10:ℝ)^9) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro m _ _
        positivity
      _ = _ := by rw [← Finset.sum_mul, amplitude_norm_sum, one_mul]
  have hz (w : Fin n → ℝ) : frequency (center n) w = 0 := by
    simp [frequency, row, center]
  have hcenter : A (center n) * J (center n) =
      (((weight 32)^n*(b-a) : ℝ) : ℂ) := by
    simp [A, J, hz, character, center_amplitude, intervalIntegral.integral_const]
    change (↑(b-a) : ℂ) * _ = _
    push_cast
    ring
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Mode n)))
    (fun m => A m * J m) (Finset.mem_univ (center n))
  dsimp only at hsplit
  rw [← hfint, hcenter] at hsplit
  have htriangle := norm_sub_le (∫ t in a..b, F t)
    (∑ m ∈ Finset.univ.erase (center n), A m * J m)
  have hsub : (∫ t in a..b, F t) - (∑ m ∈ Finset.univ.erase (center n), A m * J m) =
      (((weight 32)^n*(b-a) : ℝ) : ℂ) := by linear_combination -hsplit
  rw [hsub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold weight; positivity)] at htriangle
  have hw0 : (0:ℝ) ≤ weight 32 := by unfold weight; positivity
  have hw1 : weight 32 ≤ 1 := by unfold weight; norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
  have hlower : (weight 32)^7 ≤ (weight 32)^n :=
    pow_le_pow_of_le_one hw0 hw1 hn
  have hconst : (1/4:ℝ)^32 + 1/(10:ℝ)^9 < (weight 32)^7 := by
    unfold weight
    norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
  nlinarith only [htriangle, hFsmall, herror, mul_le_mul_of_nonneg_right hlower (sub_pos.mpr hab).le,
    mul_lt_mul_of_pos_right hconst (sub_pos.mpr hab)]


private theorem character_step_bound (x : ℝ) (N : ℕ) (hx : 0 < distInt x) :
    ‖∑ j ∈ Finset.range N, character (2*Real.pi*x) ^ j‖ ≤ 1 / distInt x := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1/2 := abs_sub_round x
  have he : character (2*Real.pi*x) = character (2*Real.pi*y) := by
    rw [show 2*Real.pi*x = 2*Real.pi*y + (round x : ℝ)*(2*Real.pi) by dsimp [y]; ring,
      character_add]
    have hk : character ((round x : ℝ)*(2*Real.pi)) = 1 := by
      unfold character
      push_cast
      convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
      ring
    rw [hk,mul_one]
  have hc : 4 * distInt x ≤ ‖character (2*Real.pi*x) - 1‖ := by
    rw [he,show distInt x = |y| by rfl]
    have hp : 0 ≤ Real.pi*|y| := by positivity
    have hq : Real.pi*|y| ≤ Real.pi/2 := by
      linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
    have hsin : 2*|y| ≤ Real.sin (Real.pi*|y|) := by
      convert Real.mul_le_sin hp hq using 1
      field_simp [Real.pi_ne_zero]
    unfold character
    rw [mul_comm ((2*Real.pi*y:ℝ):ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*y/2 = Real.pi*y by ring]
    have habs : |Real.pi*y| = Real.pi*|y| := by rw [abs_mul,abs_of_pos Real.pi_pos]
    have hs : |Real.sin (Real.pi*y)| = Real.sin (Real.pi*|y|) := by
      rw [← habs]
      apply Real.abs_sin_eq_sin_abs_of_abs_le_pi
      rw [habs]
      linarith [Real.pi_pos]
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),Real.norm_eq_abs,hs]
    linarith
  have ht := norm_sub_le (character (2*Real.pi*x)^N) (1:ℂ)
  rw [← geom_sum_mul,norm_mul] at ht
  simp only [norm_pow,character_norm,one_pow,norm_one] at ht
  apply (le_div_iff₀ hx).mpr
  have hh := mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ j ∈ Finset.range N, character (2*Real.pi*x)^j))
  nlinarith only [hh,ht, mul_nonneg hx.le (norm_nonneg (∑ j ∈ Finset.range N, character (2*Real.pi*x)^j))]

/-- Discarding modes whose increments are separated from integer
aliases bounds the error in the sum over a progression. -/
theorem projected_progression_error {ι : Type*} [DecidableEq ι]
    (modes retained : Finset ι) (A : ι → ℂ) (f : ι → ℝ) (N : ℕ) {D : ℝ}
    (hr : retained ⊆ modes) (hD : 0 < D)
    (ha : ∑ i ∈ modes, ‖A i‖ ≤ 1)
    (hf : ∀ i ∈ modes \ retained, D ≤ distInt (f i)) :
    ‖(∑ i ∈ modes, A i * ∑ j ∈ Finset.range N, character (2*Real.pi*f i)^j) -
      (∑ i ∈ retained, A i * ∑ j ∈ Finset.range N, character (2*Real.pi*f i)^j)‖ ≤ 1/D := by
  let term (i : ι) := A i * ∑ j ∈ Finset.range N, character (2*Real.pi*f i)^j
  change ‖(∑ i ∈ modes, term i) - (∑ i ∈ retained, term i)‖ ≤ 1/D
  have hs : (∑ i ∈ modes \ retained, term i) + (∑ i ∈ retained, term i) =
      ∑ i ∈ modes, term i := Finset.sum_sdiff hr
  rw [show (∑ i ∈ modes, term i) - (∑ i ∈ retained, term i) =
      ∑ i ∈ modes \ retained, term i by linear_combination -hs]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ modes \ retained, ‖A i‖*(1/D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show ‖term i‖ = ‖A i‖ * ‖∑ j ∈ Finset.range N, character (2*Real.pi*f i)^j‖
        by exact norm_mul _ _]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (character_step_bound _ _ (hD.trans_le (hf i hi))).trans
        (one_div_le_one_div_of_le hD (hf i hi))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity)
        ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun i _ _ => norm_nonneg (A i))).trans ha)

#print axioms projected_progression_error

/-- A projected sum above the blocking bound either gives a clear probe
or forces a near-integer frequency outside the retained modes. -/
theorem progression_clear_or_relation_outside {n : ℕ}
    (v x : Fin n → ℝ) (N : ℕ) (retained : Finset (Mode n)) {D : ℝ}
    (hD : 0 < D)
    (hlarge : (N:ℝ)*(1/4:ℝ)^32 + 1/D <
      (∑ m ∈ retained, (amplitude m * character (2*Real.pi*frequency m x)) *
        ∑ j ∈ Finset.range N, character (2*Real.pi*frequency m v)^j).re) :
    (∃ j : ℕ, j < N ∧ ∀ i, (1/8:ℝ) < distInt (v i*j+x i)) ∨
      ∃ m ∉ retained, distInt (frequency m v) < D := by
  classical
  by_contra! h
  let A (m : Mode n) := amplitude m * character (2*Real.pi*frequency m x)
  let J (m : Mode n) := ∑ j ∈ Finset.range N, character (2*Real.pi*frequency m v)^j
  let F (j : ℕ) : ℂ := ((∏ i, bump (v i*j+x i) : ℝ) : ℂ)
  have hsum : (∑ j ∈ Finset.range N, F j) = ∑ m, A m * J m := by
    simp only [F, product_expansion, A, J, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro j _
    rw [← character_pow]
    congr 2
    ring
  have hsmall : ‖∑ j ∈ Finset.range N, F j‖ ≤ N*(1/4:ℝ)^32 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range N, (1/4:ℝ)^32 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨i,hi⟩ := h.1 j (Finset.mem_range.mp hj)
        rw [show ‖F j‖ = ∏ l, bump (v l*j+x l) by
          simp only [F, Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_nonneg (Finset.prod_nonneg fun l _ => bump_nonneg _)]
        rw [← Finset.mul_prod_erase Finset.univ (fun l => bump (v l*j+x l)) (Finset.mem_univ i)]
        exact (mul_le_of_le_one_right (bump_nonneg _) (Finset.prod_le_one
          (fun l _ => bump_nonneg _) (fun l _ => bump_le_one _))).trans (bump_bad hi)
      _ = _ := by simp
  have hA : ∑ m, ‖A m‖ ≤ 1 := by
    simpa only [A,norm_mul,character_norm,mul_one] using (amplitude_norm_sum n).le
  have he := projected_progression_error Finset.univ retained A (fun m => frequency m v) N
    (Finset.subset_univ _) hD hA (fun m hm => h.2 m (Finset.mem_sdiff.mp hm).2)
  change ‖(∑ m, A m * J m) - (∑ m ∈ retained, A m * J m)‖ ≤ _ at he
  rw [← hsum] at he
  have hre := Complex.re_le_norm (-( (∑ j ∈ Finset.range N, F j) -
    (∑ m ∈ retained, A m * J m)))
  rw [Complex.neg_re, Complex.sub_re, norm_neg] at hre
  have hF := (Complex.re_le_norm (∑ j ∈ Finset.range N, F j)).trans hsmall
  change (N:ℝ)*(1/4:ℝ)^32 + 1/D < (∑ m ∈ retained, A m * J m).re at hlarge
  linarith

/-- Joint rejection of a sampled progression forces an integer relation
on the phase increments. The blockers may vary at every sample. -/
theorem progression_clear_or_short_relation {n : ℕ} (hn : n ≤ 7)
    (v x : Fin n → ℝ) {N : ℕ} (hN : 0 < N) :
    (∃ j : ℕ, j < N ∧ ∀ i, (1/8:ℝ) < distInt (v i*j+x i)) ∨
      ∃ m : Mode n, m ≠ center n ∧ distInt (frequency m v) ≤ (10:ℝ)^9/N := by
  let D : ℝ := (10:ℝ)^9/N
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hD : 0 < D := by dsimp [D]; positivity
  have hz (w : Fin n → ℝ) : frequency (center n) w = 0 := by
    simp [frequency,row,center]
  have hcenter : (amplitude (center n) * character (2*Real.pi*frequency (center n) x)) *
      (∑ j ∈ Finset.range N, character (2*Real.pi*frequency (center n) v)^j) =
      (((weight 32)^n*(N:ℝ) : ℝ) : ℂ) := by
    simp [hz,character,center_amplitude]
  have hlarge : (N:ℝ)*(1/4:ℝ)^32 + 1/D <
      (∑ m ∈ ({center n} : Finset (Mode n)),
        (amplitude m * character (2*Real.pi*frequency m x)) *
          ∑ j ∈ Finset.range N, character (2*Real.pi*frequency m v)^j).re := by
    rw [Finset.sum_singleton,hcenter,Complex.ofReal_re]
    have hw0 : (0:ℝ) ≤ weight 32 := by unfold weight; positivity
    have hw1 : weight 32 ≤ 1 := by unfold weight; norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
    have hlower := pow_le_pow_of_le_one hw0 hw1 hn
    have hconst : (1/4:ℝ)^32 + 1/(10:ℝ)^9 < (weight 32)^7 := by
      unfold weight
      norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
    have hdiv : 1/D = (N:ℝ)/(10:ℝ)^9 := by dsimp [D]; rw [one_div_div]
    rw [hdiv]
    nlinarith only [mul_le_mul_of_nonneg_right hlower hp.le,
      mul_lt_mul_of_pos_right hconst hp]
  rcases progression_clear_or_relation_outside v x N {center n} hD hlarge with h | h
  · exact Or.inl h
  · obtain ⟨m,hm,h⟩ := h
    exact Or.inr ⟨m,by simpa using hm,h.le⟩

#print axioms progression_clear_or_relation_outside

theorem row_ne_zero {n : ℕ} {m : Mode n} (hm : m ≠ center n) : row m ≠ 0 := by
  intro h
  apply hm
  funext i
  apply Fin.ext
  have hh := congrFun h i
  change ((m i).val : ℤ) - 32 = 0 at hh
  change (m i).val = 32
  omega

theorem row_bounds {n : ℕ} (m : Mode n) (i : Fin n) :
    -(32:ℤ) ≤ row m i ∧ row m i ≤ 32 := by
  have hi := (m i).isLt
  unfold row
  omega

/-- All candidate relation rows, with the zero row removed. -/
def catalogue (n : ℕ) : Finset (Mode n) := Finset.univ.erase (center n)

theorem mem_catalogue {n : ℕ} (m : Mode n) :
    m ∈ catalogue n ↔ m ≠ center n := by
  simp only [catalogue, Finset.mem_erase, Finset.mem_univ, and_true]

/-- A progression at setter rate `s` gives an absolute residual bound
of `10^9 s/N`, independent of which reading rejects each probe. -/
theorem setter_progression_clear_or_short_row {n : ℕ} (hn : n ≤ 7)
    (rates phase : Fin n → ℝ) {s R : ℝ} (hs : 0 < s)
    (hR : ∀ i, |rates i| ≤ R*s) {N : ℕ} (hN : 0 < N) :
    (∃ j : ℕ, j < N ∧ ∀ i, (1/8:ℝ) < distInt (rates i*(j/s)+phase i)) ∨
      ∃ m ∈ catalogue n, ∃ k : ℤ, |(k:ℝ)| ≤ (n:ℝ)*32*R+1/2 ∧
        |frequency m rates - (k:ℝ)*s| ≤ (10:ℝ)^9*s/N := by
  rcases progression_clear_or_short_relation hn (fun i => rates i/s) phase hN with h | h
  · obtain ⟨j,hj,h⟩ := h
    exact Or.inl ⟨j,hj,fun i => by simpa only [div_mul_eq_mul_div, mul_div_assoc] using h i⟩
  · obtain ⟨m,hm,h⟩ := h
    let k := round (frequency m (fun i => rates i/s))
    change |frequency m (fun i => rates i/s)-(k:ℝ)| ≤ _ at h
    have he : frequency m (fun i => rates i/s) = frequency m rates/s := by
      simp only [frequency,mul_div_assoc,Finset.sum_div]
    rw [he] at h
    refine Or.inr ⟨m,(mem_catalogue m).mpr hm,k,?_,?_⟩
    · have hfreq : |frequency m rates/s| ≤ (n:ℝ)*32*R := by
        rw [abs_div,abs_of_pos hs]
        apply (div_le_iff₀ hs).mpr
        unfold frequency
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ i : Fin n, 32*(R*s) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            have hb : |(row m i:ℝ)| ≤ 32 := by
              rw [abs_le]
              exact ⟨by exact_mod_cast (row_bounds m i).1, by exact_mod_cast (row_bounds m i).2⟩
            exact mul_le_mul hb (hR i) (abs_nonneg _) (by norm_num)
          _ = _ := by simp [Finset.sum_const]; ring
      have hk : |frequency m rates/s-(k:ℝ)| ≤ 1/2 := by
        simpa only [k,he] using abs_sub_round (frequency m (fun i => rates i/s))
      have ht := abs_sub (frequency m rates/s) (frequency m rates/s-(k:ℝ))
      rw [sub_sub_cancel] at ht
      linarith
    · have hr' : |(frequency m rates/s-(k:ℝ))*s| ≤ (10:ℝ)^9/(N:ℝ)*s := by
        rw [abs_mul,abs_of_pos hs]
        exact mul_le_mul_of_nonneg_right h hs.le
      have hmul : (frequency m rates/s-(k:ℝ))*s = frequency m rates-(k:ℝ)*s := by
        rw [sub_mul,div_mul_cancel₀ _ hs.ne']
      rw [hmul] at hr'
      linarith only [hr', show (10:ℝ)^9/(N:ℝ)*s = (10:ℝ)^9*s/N by ring]

#print axioms setter_progression_clear_or_short_row

/-- The exact sum over a full cyclic grid keeps just the integer
frequencies divisible by the modulus. -/
theorem cyclic_character_sum (D : ℕ) (hD : 0 < D) (a : ℤ) :
    (∑ k ∈ Finset.range D, character (2*Real.pi*((a : ℝ)/D)*(k : ℝ))) =
      if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  classical
  let z := character (2*Real.pi*((a : ℝ)/D))
  have dp : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : z^D = 1 := by
    rw [← character_pow]
    have he : ((D : ℕ) : ℝ)*(2*Real.pi*((a : ℝ)/D)) = (a : ℝ)*(2*Real.pi) := by
      field_simp
    rw [he]
    unfold character
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I a using 2; ring
  have hone : z = 1 ↔ (D : ℤ) ∣ a := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
      have hr : 2*Real.pi*((a : ℝ)/D) = (k : ℝ)*(2*Real.pi) := by
        have him := congrArg Complex.im hk
        simpa [Complex.mul_im,Complex.mul_re] using him
      refine ⟨k,?_⟩
      have he : (a : ℝ)/D = k := by
        apply (mul_left_cancel₀ (show (2 : ℝ)*Real.pi ≠ 0 by positivity))
        linarith only [hr,mul_comm (k : ℝ) (2*Real.pi)]
      have hk' := (div_eq_iff dp.ne').mp he
      exact_mod_cast (show (a : ℝ) = (D : ℝ)*k by linarith only [hk',mul_comm (k : ℝ) D])
    · rintro ⟨k,hk⟩
      have he : (a : ℝ) = (D : ℝ)*k := by exact_mod_cast hk
      dsimp [z]
      rw [he,mul_div_cancel_left₀ _ dp.ne',show 2*Real.pi*(k : ℝ) = (k : ℝ)*(2*Real.pi) by ring]
      unfold character
      push_cast
      convert Complex.exp_int_mul_two_pi_mul_I k using 2; ring
  have series :
      (∑ k ∈ Finset.range D, character (2*Real.pi*((a : ℝ)/D)*(k : ℝ))) =
        ∑ k ∈ Finset.range D, z^k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← character_pow]
    congr 1
    ring
  rw [series]
  split_ifs with hd
  · simp [(hone.mpr hd)]
  · have dz : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hd (hone.mp h))
    exact (mul_eq_zero.mp (by rw [geom_sum_mul,hpow,sub_self])).resolve_right dz

private theorem cyclic_bump_sum_small {n : ℕ} (p : Fin n → ℤ)
    (x : Fin n → ℝ) (D : ℕ)
    (h : ∀ k : ℕ, k < D → ∃ i, distInt ((p i : ℝ)*((k : ℝ)/D)+x i) ≤ 1/6) :
    ‖∑ k ∈ Finset.range D,
      ((∏ i, bump (((p i : ℝ)/D)*(k : ℝ)+x i) : ℝ) : ℂ)‖ ≤ (D : ℝ)*(1/4:ℝ)^32 := by
  let v : Fin n → ℝ := fun i => (p i : ℝ)/D
  let F (k : ℕ) : ℂ := ((∏ i, bump (v i*k+x i) : ℝ) : ℂ)
  change ‖∑ k ∈ Finset.range D, F k‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range D, (1/4:ℝ)^32 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨i,hi⟩ := h k (Finset.mem_range.mp hk)
      have hi' : distInt (v i*k+x i) ≤ 1/6 := by
        simpa only [v,div_mul_eq_mul_div,mul_div_assoc] using hi
      rw [show ‖F k‖ = ∏ l, bump (v l*k+x l) by
        simp only [F,Complex.norm_real,Real.norm_eq_abs]
        exact abs_of_nonneg (Finset.prod_nonneg fun l _ => bump_nonneg _)]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => bump (v l*k+x l)) (Finset.mem_univ i)]
      exact (mul_le_of_le_one_right (bump_nonneg _) (Finset.prod_le_one
        (fun l _ => bump_nonneg _) (fun l _ => bump_le_one _))).trans (bump_bad_sixth hi')
    _ = _ := by simp

/-- The cyclic test can keep already identified modes. If those
modes supply sufficient average clearance, failure forces another
exact congruence outside the retained set. -/
theorem cyclic_grid_clear_or_relation_outside {n : ℕ}
    (p : Fin n → ℤ) (x : Fin n → ℝ) (D : ℕ) (hD : 0 < D)
    (retained : Finset (Mode n))
    (large : (D : ℝ)*(1/4:ℝ)^32 <
      (∑ m ∈ retained, if (D : ℤ) ∣ ∑ i, row m i*p i then
        amplitude m * character (2*Real.pi*frequency m x) * (D : ℂ) else 0).re) :
    (∃ k : ℕ, k < D ∧ ∀ i, (1/6 : ℝ) <
      distInt ((p i : ℝ)*((k : ℝ)/D)+x i)) ∨
    ∃ m ∉ retained, (D : ℤ) ∣ ∑ i, row m i*p i := by
  classical
  by_contra! failed
  let v : Fin n → ℝ := fun i => (p i : ℝ)/D
  let F (k : ℕ) : ℂ := ((∏ i, bump (v i*k+x i) : ℝ) : ℂ)
  let A (m : Mode n) := amplitude m * character (2*Real.pi*frequency m x)
  let term (m : Mode n) :=
    if (D : ℤ) ∣ ∑ i, row m i*p i then A m * (D : ℂ) else 0
  have ht (m : Mode n) : frequency m v = ((∑ i, row m i*p i : ℤ) : ℝ)/D := by
    simp only [frequency,v,Finset.sum_div,mul_div_assoc,Int.cast_sum,Int.cast_mul]
  have hsum : (∑ k ∈ Finset.range D, F k) = ∑ m ∈ retained, term m := by
    calc
      _ = ∑ m, term m := by
        simp only [F,product_expansion]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.mul_sum,ht,cyclic_character_sum D hD]
        simp only [term,A]
        split_ifs <;> simp
      _ = _ := (Finset.sum_subset (Finset.subset_univ retained) (fun m _ hm => by
        simp only [term,if_neg (failed.2 m hm)])).symm
  have small := (Complex.re_le_norm _).trans (cyclic_bump_sum_small p x D failed.1)
  change (∑ k ∈ Finset.range D, F k).re ≤ _ at small
  rw [hsum] at small
  exact large.not_ge small

/-- Every full cyclic grid either clears its shifted phase block or
has a nonzero short row whose integer frequency is zero modulo D. -/
theorem cyclic_grid_clear_or_short_relation {n : ℕ} (hn : n ≤ 7)
    (p : Fin n → ℤ) (x : Fin n → ℝ) (D : ℕ) (hD : 0 < D) :
    (∃ k : ℕ, k < D ∧ ∀ i, (1/6 : ℝ) <
      distInt ((p i : ℝ)*((k : ℝ)/D)+x i)) ∨
    ∃ u : Fin n → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ 32) ∧
      (D : ℤ) ∣ ∑ i, u i*p i := by
  have hz : frequency (center n) x = 0 := by simp [frequency,row,center]
  have hdot : (∑ i, row (center n) i*p i) = 0 := by simp [row,center]
  have hlarge : (D : ℝ)*(1/4:ℝ)^32 <
      (∑ m ∈ ({center n} : Finset (Mode n)), if (D : ℤ) ∣ ∑ i, row m i*p i then
        amplitude m * character (2*Real.pi*frequency m x) * (D : ℂ) else 0).re := by
    classical
    rw [Finset.sum_singleton, hdot, if_pos (dvd_zero _), hz]
    have hc : amplitude (center n) * character (2*Real.pi*0) * (D : ℂ) =
        (((weight 32)^n*(D : ℝ) : ℝ) : ℂ) := by
      simp [character,center_amplitude,mul_comm]
    rw [hc,Complex.ofReal_re]
    have hw0 : (0:ℝ) ≤ weight 32 := by unfold weight; positivity
    have hw1 : weight 32 ≤ 1 := by
      unfold weight
      norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
    have hlow := pow_le_pow_of_le_one hw0 hw1 hn
    have hstrict : (1/4:ℝ)^32 < (weight 32)^7 := by
      unfold weight
      norm_num [show Nat.choose 64 32 = 1832624140942590534 by decide]
    have dp : (0 : ℝ) < D := by exact_mod_cast hD
    nlinarith only [mul_lt_mul_of_pos_right (hstrict.trans_le hlow) dp]
  rcases cyclic_grid_clear_or_relation_outside p x D hD {center n} hlarge with clear | ⟨m,hm,hd⟩
  · exact Or.inl clear
  · exact Or.inr ⟨row m,row_ne_zero (by simpa using hm),fun i => abs_le.mpr (row_bounds m i),hd⟩

#print axioms cyclic_grid_clear_or_short_relation
#print axioms cyclic_grid_clear_or_relation_outside

noncomputable def reducedReadings (v : Fin 8 → ℝ) (k : Fin 8) (j : Fin 7)
    (minimum : ℝ) : Fin 6 → ℝ :=
  fun i => |v (k.succAbove (j.succAbove i)) - v k| / minimum

private theorem pinned_clear {t : ℝ} (ht : t ∈ Icc (1/8:ℝ) (7/8)) :
    (1/8:ℝ) ≤ distInt t := by
  unfold distInt
  by_cases h : round t ≤ 0
  · have hcast : (round t : ℝ) ≤ 0 := by exact_mod_cast h
    exact (by linarith [ht.1] : (1/8:ℝ) ≤ t - (round t : ℝ)).trans (le_abs_self _)
  · have hi : 1 ≤ round t := by omega
    have hcast : (1:ℝ) ≤ (round t : ℝ) := by exact_mod_cast hi
    exact (by linarith [ht.2] : (1/8:ℝ) ≤ -(t - (round t : ℝ))).trans (neg_le_abs _)

/-- Every arrangement and subject either has a witness in the first normalized
window, or its six other normalized readings enter one of the explicitly
bounded nonzero relation slabs. -/
theorem arrangement_first_window (v : Fin 8 → ℝ) (hv : IsArrangement v) (k : Fin 8)
    {minimum : ℝ} (hm : IsDmin v k minimum) :
    ∃ j : Fin 7, |v (k.succAbove j)-v k| = minimum ∧
      ((∃ t ∈ Icc (1/8:ℝ) (7/8), IsolatedAt v k (t/minimum)) ∨
        ∃ m ∈ catalogue 6, |frequency m (reducedReadings v k j minimum)| ≤
          (4*10^9/3:ℝ)) := by
  obtain ⟨l, hl, hval⟩ := Finset.mem_image.mp hm.1
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl).1
  refine ⟨j,hval,?_⟩
  have hmpos := Cascade.disparitySet_pos hv k minimum hm.1
  rcases clear_or_short_relation (by decide : 6 ≤ 7) (reducedReadings v k j minimum)
      (fun _ => 0) (by norm_num : (1/8:ℝ) < 7/8) with hc | hr
  · obtain ⟨t,ht,hi⟩ := hc
    refine Or.inl ⟨t,ht,(Cascade.isolatedAt_iff_lonelyAt v k _).2 ?_⟩
    intro d hd
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl).1
    by_cases h : r = j
    · subst r
      rw [hval, mul_div_cancel₀ t hmpos.ne']
      exact pinned_clear ht
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      have hh := (hi i).le
      simp only [reducedReadings, add_zero] at hh
      convert hh using 2
      ring
  · obtain ⟨m,hn,hr⟩ := hr
    have he : (10:ℝ)^9 / ((7/8)-(1/8)) = 4*10^9/3 := by norm_num
    apply Or.inr
    refine ⟨m,(mem_catalogue m).2 hn,?_⟩
    rw [← he]
    exact hr

theorem arrangement_cascade_or_relation (v : Fin 8 → ℝ) (hv : IsArrangement v) (k : Fin 8)
    {minimum : ℝ} (hm : IsDmin v k minimum) :
    CascadeFixes (disparitySet v k) (1/(8*minimum)) ∨
      ∃ j : Fin 7, |v (k.succAbove j)-v k| = minimum ∧
        ∃ m ∈ catalogue 6, |frequency m (reducedReadings v k j minimum)| ≤
          (4*10^9/3:ℝ) := by
  obtain ⟨j, hj, h⟩ := arrangement_first_window v hv k hm
  rcases h with ⟨t,ht,hiso⟩ | hr
  · have hmpos := Cascade.disparitySet_pos hv k minimum hm.1
    exact Or.inl ((Cascade.cascadeFixes_iff_isolation hv hm).1
      ⟨t/minimum, div_pos (by linarith [ht.1]) hmpos, hiso⟩)
  · exact Or.inr ⟨j,hj,hr⟩

#print axioms projected_integral_error
#print axioms clear_or_short_relation
#print axioms arrangement_cascade_or_relation



/-- On an unrestricted positive time horizon the finite relation catalogue
can use exact equalities. Taking a longer interval makes the error in
the short relation arbitrarily small with the same finite set of rows. -/
theorem clear_or_exact_relation {n : ℕ} (hn : n ≤ 7) (v x : Fin n → ℝ) :
    (∃ t : ℝ, 0 < t ∧ ∀ i, (1/8:ℝ) < distInt (v i*t+x i)) ∨
      ∃ m ∈ catalogue n, frequency m v = 0 := by
  classical
  by_contra! h
  let s : ℝ := ∑ m ∈ catalogue n, (1:ℝ)/|frequency m v|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  let b := 2+10^9*s
  have hab : (1:ℝ) < b := by dsimp [b]; linarith
  rcases clear_or_short_relation hn v x hab with hc | ⟨m,hm,hf⟩
  · obtain ⟨t,ht,hi⟩ := hc
    obtain ⟨i,hi'⟩ := h.1 t (lt_of_lt_of_le zero_lt_one ht.1)
    exact (hi i).not_ge hi'
  · have hmem := (mem_catalogue m).2 hm
    have hp : 0 < |frequency m v| := abs_pos.mpr (h.2 m hmem)
    have hle : (1:ℝ)/|frequency m v| ≤ s :=
      Finset.single_le_sum (f := fun j => (1:ℝ)/|frequency j v|)
        (fun j _ => by positivity) hmem
    have hs' := (div_le_iff₀ hp).1 hle
    have hf' := (le_div_iff₀ (sub_pos.mpr hab)).1 hf
    dsimp [b] at hf'
    nlinarith only [hf',hp,show (10:ℝ)^9 ≤ (10:ℝ)^9*s*|frequency m v| by
      linear_combination ((10:ℝ)^9)*hs']

/-- For any real eight-runner arrangement and any subject, either the
cascade reaches a fixed point or the seven disparities satisfy an exact
relation in the same finite catalogue. -/
theorem arrangement_cascade_or_exact_relation (v : Fin 8 → ℝ) (hv : IsArrangement v)
    (k : Fin 8) {minimum : ℝ} (hm : IsDmin v k minimum) :
    CascadeFixes (disparitySet v k) (1/(8*minimum)) ∨
      ∃ m ∈ catalogue 7, frequency m (fun i => |v (k.succAbove i)-v k|) = 0 := by
  rcases clear_or_exact_relation (by decide : 7 ≤ 7)
      (fun i => |v (k.succAbove i)-v k|) (fun _ => 0) with hc | hr
  · obtain ⟨t,ht,hi⟩ := hc
    apply Or.inl
    apply (Cascade.cascadeFixes_iff_isolation hv hm).1
    refine ⟨t,ht,(Cascade.isolatedAt_iff_lonelyAt v k _).2 ?_⟩
    intro d hd
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl).1
    simpa only [add_zero] using (hi i).le
  · exact Or.inr hr

#print axioms clear_or_exact_relation
#print axioms arrangement_cascade_or_exact_relation



/-- Classical isolation for arbitrary real arrangements is equivalent to
checking the finite set of exact, nonzero relation types. Each type is
an obligation on the arrangements satisfying its relation. -/
theorem lonelyRunnerEight_iff_exact_types :
    LonelyRunnerEight ↔
      ∀ m ∈ catalogue 7, ∀ v : Fin 8 → ℝ, IsArrangement v →
        ∀ k : Fin 8, frequency m (fun i => |v (k.succAbove i)-v k|) = 0 →
          Isolation v k := by
  constructor
  · intro h _ _ v hv k _
    exact h v hv k
  · intro h v hv k
    obtain ⟨minimum,hm⟩ := Cascade.exists_dmin (v := v) k
    rcases arrangement_cascade_or_exact_relation v hv k hm with hfix | ⟨m,hmem,he⟩
    · exact (Cascade.cascadeFixes_iff_isolation hv hm).2 hfix
    · exact h m hmem v hv k he

/-- The corresponding finite reduction for any allowed time set that contains
the first window, including the union of the two cascade windows.
The type of a normalized input includes its pinned minimum label. -/
theorem windows_iff_bounded_types (W : Set ℝ) (hW : Icc (1/8:ℝ) (7/8) ⊆ W) :
    (∀ v : Fin 8 → ℝ, IsArrangement v → ∀ (k : Fin 8) (minimum : ℝ),
      IsDmin v k minimum → ∃ t ∈ W, IsolatedAt v k (t/minimum)) ↔
    (∀ m ∈ catalogue 6, ∀ v : Fin 8 → ℝ, IsArrangement v →
      ∀ (k : Fin 8) (minimum : ℝ), IsDmin v k minimum →
        ∀ j : Fin 7, |v (k.succAbove j)-v k| = minimum →
          |frequency m (reducedReadings v k j minimum)| ≤ (4*10^9/3:ℝ) →
            ∃ t ∈ W, IsolatedAt v k (t/minimum)) := by
  constructor
  · intro h _ _ v hv k minimum hm _ _ _
    exact h v hv k minimum hm
  · intro h v hv k minimum hm
    obtain ⟨j,hj,hw | ⟨m,hmem,hfreq⟩⟩ := arrangement_first_window v hv k hm
    · obtain ⟨t,ht,hiso⟩ := hw
      exact ⟨t,hW ht,hiso⟩
    · exact h m hmem v hv k minimum hm j hj hfreq

#print axioms lonelyRunnerEight_iff_exact_types
#print axioms windows_iff_bounded_types

end Fresh.FiniteRelations
