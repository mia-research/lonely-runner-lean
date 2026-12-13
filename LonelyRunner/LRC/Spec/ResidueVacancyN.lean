import LonelyRunner.LRC.Spec.PeriodicEscapeN
import LonelyRunner.LRC.Spec.GlobalIsolationN
import LonelyRunner.LRC.Spec.MirrorCentreN

/-!
# Residue vacancies after the first moves; the deletion filter; the mirror (E1086)

Readings are positive integers `A` (differences from a subject of positive speed), threshold `1/n`.

From the colleague note "Beyond the spine — residue vacancies in primitive non-AP cascades" (2026-12-13):

* `one_move` — `n ≥ 4`, `1 ∈ A`, the largest reading `q = n k`, every other reading with residue in
  `[1, n − 2]` mod `n`: `A` is lonely at `E = 1/n + 1/(n q)`, and blocked at every `s ∈ (0, E)`.
* `two_move` — `n ≥ 4`, `q = n k` and `p = q − 1` in `A`, every other reading below `p` with residue in
  `[1, n − 3]`: lonely at `E = 1/n + 2/(n p)`, blocked at every `s ∈ (0, E)`.
* `one_move_landing`, `two_move_landing` — the cascade from `t = 1/n` has a fixed point, and every fixed point
  reached is `E` (by `GlobalIsolation.isolated_of_lonely`).
* `one_move_six`, `two_move_six` — the note's order-six examples `(1, 2, 3, 8, 12)` (first `13/72`) and
  `(1, 2, 8, 11, 12)` (first `13/66`).

From E1085 (the notes on phase locking):

* `deletion_filter` — `n ≥ 4`, order `n − 1` (`ExistenceAtN (n − 1)`), at most `n − 1` positive integer
  readings, one reading `q`, and a common divisor `g > 1` of all the others that does not divide `q`:
  `A` is lonely at some positive instant.
* `mirror` — readings with a common period `P` (`a P ∈ ℤ`): clear at `t` iff clear at `P − t`.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.ResidueVacancy

open MomentIterationN LRC.MirrorCentre LRC.SpecN.ArrangementGrid

/-- Circular distance is at most the distance to any integer. -/
theorem circDist_le_abs_sub (x : ℝ) (z : ℤ) : circDist x ≤ |x - z| := by
  have e : circDist x = circDist (x - z) := by
    rw [show x = (x - z) + ((z : ℤ) : ℝ) by ring, circDist_add_int_ag]; ring_nf
  rw [e]
  set y := x - z
  have key : ∀ y : ℝ, 0 ≤ y → circDist y ≤ y := by
    intro y hy
    have hf : Int.fract y ≤ y := by
      rw [Int.fract]; have : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.mpr hy
      linarith
    unfold circDist; exact le_trans (min_le_left _ _) hf
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact key y hy
  · rw [abs_of_neg hy, ← circDist_neg_ag]; exact key (-y) (by linarith)

/-- A reading `a = n m + j` with `1 ≤ j` and `j/n + δ ≤ (n − 1)/n`, `0 ≤ δ`, is clear at a time where its
reading is `a/n + δ`. -/
theorem clear_of_residue {n a : ℕ} (hn : 2 ≤ n) {δ x : ℝ} (hx : x = (a : ℝ) / n + δ) (hδ : 0 ≤ δ)
    (hj1 : 1 ≤ a % n) (hj : ((a % n : ℕ) : ℝ) / n + δ ≤ 1 - 1 / n) :
    (n : ℝ)⁻¹ ≤ circDist x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdm : (a : ℝ) = n * ((a / n : ℕ) : ℝ) + ((a % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a n).symm
  have hj1' : (1 : ℝ) ≤ ((a % n : ℕ) : ℝ) := by exact_mod_cast hj1
  have hsplit : x = ((a / n : ℕ) : ℝ) + (((a % n : ℕ) : ℝ) / n + δ) := by
    rw [hx, hdm]; field_simp; ring
  have hinv : (n : ℝ)⁻¹ = 1 / n := by rw [one_div]
  apply circDist_ge_of_window (m := ((a / n : ℕ) : ℤ)) _ _ (by positivity)
  · rw [Int.cast_natCast, hsplit, hinv]
    have : (1 : ℝ) / n ≤ ((a % n : ℕ) : ℝ) / n := div_le_div_of_nonneg_right hj1' hn0.le
    linarith
  · rw [Int.cast_natCast, hsplit, hinv]; linarith

theorem blocked_one {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hs1 : s < 1 / n) :
    circDist ((1 : ℕ) * s) < (n : ℝ)⁻¹ := by
  have := circDist_le_abs_sub ((1 : ℕ) * s) 0
  simp only [Nat.cast_one, one_mul, Int.cast_zero, sub_zero] at this ⊢
  rw [abs_of_pos hs] at this; rw [inv_eq_one_div]; linarith

theorem blocked_near {n : ℕ} {x : ℝ} (z : ℤ) (h : |x - z| < 1 / n) : circDist x < (n : ℝ)⁻¹ := by
  have := circDist_le_abs_sub x z; rw [inv_eq_one_div]; linarith

/-- **One move.**  The largest reading is the only multiple of `n`; no reading is `−1` mod `n`. -/
theorem one_move {n : ℕ} (hn : 4 ≤ n) (A : Finset ℕ) (h1 : 1 ∈ A) {q k : ℕ} (hqA : q ∈ A) (hqk : q = n * k)
    (hk : 1 ≤ k) (hmax : ∀ a ∈ A, a ≤ q)
    (hres : ∀ a ∈ A, a ≠ q → 1 ≤ a % n ∧ a % n ≤ n - 2) :
    (∀ a ∈ A, (n : ℝ)⁻¹ ≤ circDist ((a : ℝ) * (1 / n + 1 / (n * q)))) ∧
      ∀ s : ℝ, 0 < s → s < 1 / n + 1 / (n * q) → ∃ a ∈ A, circDist ((a : ℝ) * s) < (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (q : ℝ) = n * k := by rw [hqk]; push_cast; ring
  have hq0 : (0 : ℝ) < q := by rw [hqR]; positivity
  refine ⟨fun a ha => ?_, fun s hs hsE => ?_⟩
  · by_cases haq : a = q
    · subst haq
      have : (a : ℝ) * (1 / n + 1 / (n * a)) = ((k : ℤ) : ℝ) + 1 / n := by
        push_cast; field_simp; rw [hqR]
      rw [this]
      apply circDist_ge_of_window (m := (k : ℤ)) _ _ (by positivity)
      · rw [inv_eq_one_div]
      · rw [inv_eq_one_div]
        have : (2 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast (by omega : 2 ≤ n)
        linarith [show (1 : ℝ) / n + 1 / n = 2 / n by ring]
    · obtain ⟨hj1, hj2⟩ := hres a ha haq
      have haq' : (a : ℝ) ≤ q := by exact_mod_cast hmax a ha
      have hj2' : ((a % n : ℕ) : ℝ) ≤ n - 2 := by
        have : a % n + 2 ≤ n := by omega
        have : ((a % n : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast this
        linarith
      apply clear_of_residue (by omega) (δ := a / (n * q)) (by field_simp) (by positivity) hj1
      have hd : (a : ℝ) / (n * q) ≤ 1 / n := by
        rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
      have : ((a % n : ℕ) : ℝ) / n ≤ (n - 2) / n := div_le_div_of_nonneg_right hj2' hn0.le
      have e : ((n : ℝ) - 2) / n = 1 - 2 / n := by field_simp
      linarith [show (2 : ℝ) / n = 1 / n + 1 / n by ring]
  · by_cases hs1 : s < 1 / n
    · exact ⟨1, h1, blocked_one (by omega) hs hs1⟩
    · push Not at hs1
      refine ⟨q, hqA, blocked_near (k : ℤ) ?_⟩
      have hl : (k : ℝ) ≤ q * s := by
        have : (q : ℝ) * (1 / n) = k := by rw [hqR]; field_simp
        nlinarith
      have hu : (q : ℝ) * s < k + 1 / n := by
        have : (q : ℝ) * (1 / n + 1 / (n * q)) = k + 1 / n := by rw [hqR]; field_simp
        nlinarith
      rw [abs_lt]; push_cast; constructor <;> linarith [show (0 : ℝ) < 1 / n by positivity]

/-- **Two moves.**  `q = n k` and `p = q − 1` are readings; the others lie below `p` with residues in
`[1, n − 3]`. -/
theorem two_move {n : ℕ} (hn : 4 ≤ n) (A : Finset ℕ) (h1 : 1 ∈ A) {q p k : ℕ} (hqA : q ∈ A)
    (hpA : p ∈ A) (hqk : q = n * k) (hk : 1 ≤ k) (hpq : p + 1 = q)
    (hres : ∀ a ∈ A, a ≠ q → a ≠ p → a < p ∧ 1 ≤ a % n ∧ a % n ≤ n - 3) :
    (∀ a ∈ A, (n : ℝ)⁻¹ ≤ circDist ((a : ℝ) * (1 / n + 2 / (n * p)))) ∧
      ∀ s : ℝ, 0 < s → s < 1 / n + 2 / (n * p) → ∃ a ∈ A, circDist ((a : ℝ) * s) < (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (q : ℝ) = n * k := by rw [hqk]; push_cast; ring
  have hpR : (p : ℝ) = n * k - 1 := by
    have : (p : ℝ) + 1 = q := by exact_mod_cast hpq
    linarith
  have hqn : (n : ℝ) ≤ q := by rw [hqR]; nlinarith
  have hp0 : (0 : ℝ) < p := by rw [hpR]; nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨fun a ha => ?_, fun s hs hsE => ?_⟩
  · by_cases haq : a = q
    · subst haq
      -- q E = k + 2q/(n p)
      have e : (a : ℝ) * (1 / n + 2 / (n * p)) = ((k : ℤ) : ℝ) + 2 * a / (n * p) := by
        push_cast; field_simp; rw [hqR]; ring
      rw [e]
      apply circDist_ge_of_window (m := (k : ℤ)) _ _ (by positivity)
      · have : (1 : ℝ) / n ≤ 2 * a / (n * p) := by
          rw [div_le_div_iff₀ hn0 (by positivity)]; nlinarith
        rw [inv_eq_one_div]; linarith
      · have : 2 * (a : ℝ) / (n * p) ≤ 1 - 1 / n := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 - 1 / (n : ℝ)) * (n * p) = (n - 1) * p := by field_simp
          rw [this, hpR]; rw [hqR] at hqn ⊢; nlinarith
        rw [inv_eq_one_div]; linarith
    · by_cases hap : a = p
      · subst hap
        have e : (a : ℝ) * (1 / n + 2 / (n * a)) = ((k : ℤ) : ℝ) + 1 / n := by
          push_cast; field_simp; rw [hpR]; ring
        rw [e]
        apply circDist_ge_of_window (m := (k : ℤ)) _ _ (by positivity)
        · rw [inv_eq_one_div]
        · rw [inv_eq_one_div]
          have : (2 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
          linarith [show (1 : ℝ) / n + 1 / n = 2 / n by ring]
      · obtain ⟨hap', hj1, hj2⟩ := hres a ha haq hap
        have hapR : (a : ℝ) < p := by exact_mod_cast hap'
        have hj2' : ((a % n : ℕ) : ℝ) ≤ n - 3 := by
          have : a % n + 3 ≤ n := by omega
          have : ((a % n : ℕ) : ℝ) + 3 ≤ n := by exact_mod_cast this
          linarith
        apply clear_of_residue (by omega) (δ := 2 * a / (n * p)) (by field_simp) (by positivity) hj1
        have hd : 2 * (a : ℝ) / (n * p) ≤ 2 / n := by
          rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
        have : ((a % n : ℕ) : ℝ) / n ≤ (n - 3) / n := div_le_div_of_nonneg_right hj2' hn0.le
        have e : ((n : ℝ) - 3) / n = 1 - 3 / n := by field_simp
        linarith [show (3 : ℝ) / n = 2 / n + 1 / n by ring]
  · by_cases hs1 : s < 1 / n
    · exact ⟨1, h1, blocked_one (by omega) hs hs1⟩
    push Not at hs1
    by_cases hs2 : s < 1 / n + 1 / (n * q)
    · refine ⟨q, hqA, blocked_near (k : ℤ) ?_⟩
      have hl : (k : ℝ) ≤ q * s := by
        have : (q : ℝ) * (1 / n) = k := by rw [hqR]; field_simp
        nlinarith
      have hu : (q : ℝ) * s < k + 1 / n := by
        have : (q : ℝ) * (1 / n + 1 / (n * q)) = k + 1 / n := by rw [hqR]; field_simp
        nlinarith
      rw [abs_lt]; push_cast; constructor <;> linarith [show (0 : ℝ) < 1 / n by positivity]
    · push Not at hs2
      refine ⟨p, hpA, blocked_near (k : ℤ) ?_⟩
      have hl : (k : ℝ) - 1 / (n * q) ≤ p * s := by
        have : (p : ℝ) * (1 / n + 1 / (n * q)) = k - 1 / (n * q) := by
          rw [hpR]; rw [hqR]; field_simp; ring
        nlinarith
      have hu : (p : ℝ) * s < k + 1 / n := by
        have : (p : ℝ) * (1 / n + 2 / (n * p)) = k + 1 / n := by
          have e2 : (p : ℝ) * (1 / n + 2 / (n * p)) = (p + 2) / n := by field_simp
          rw [e2, hpR]; field_simp; ring
        nlinarith
      have hsmall : 1 / ((n : ℝ) * q) < 1 / n := by
        rw [div_lt_div_iff₀ (by positivity) hn0]; nlinarith
      rw [abs_lt]; push_cast; constructor <;> linarith [show (0 : ℝ) < 1 / n by positivity]

/-- The reading set as reals. -/
noncomputable def ds (A : Finset ℕ) : Finset ℝ := A.image (fun a : ℕ => (a : ℝ))

/-- From the two halves (clear at `E`, blocked before `E`): the cascade lands at `E`. -/
theorem landing_of_first {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (h1 : 1 ∈ A) {E : ℝ}
    (hE : 0 < E) (hclear : ∀ a ∈ A, (n : ℝ)⁻¹ ≤ circDist ((a : ℝ) * E))
    (hblk : ∀ s : ℝ, 0 < s → s < E → ∃ a ∈ A, circDist ((a : ℝ) * s) < (n : ℝ)⁻¹) :
    GlobalIsolation.Isolated n (ds A) ∧
      ∀ N : ℕ, move n (ds A) ((move n (ds A))^[N] (1 / (n * 1))) = (move n (ds A))^[N] (1 / (n * 1)) →
        (move n (ds A))^[N] (1 / (n * 1)) = E := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  have hpos : ∀ d ∈ ds A, 0 < d := by
    intro d hd; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd; exact_mod_cast hA a ha
  have h1' : (1 : ℝ) ∈ ds A := Finset.mem_image.mpr ⟨1, h1, by simp⟩
  have hl : Lonely n (ds A) E := by
    intro d hd; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd; exact hclear a ha
  refine ⟨(GlobalIsolation.isolated_of_lonely hpos h1' hE hl).1, fun N hfix => ?_⟩
  have hfirst := first_isolation_of_fixed (n := n) hpos h1' N hfix
  have hle := hfirst.2 E hE hl
  have hge := iterate_ge (n := n) (ds A) (1 / (n * 1)) N
  have hpos' : 0 < (move n (ds A))^[N] (1 / (n * 1)) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < 1 / (n * 1) := by positivity
    linarith
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  obtain ⟨a, ha, hb⟩ := hblk _ hpos' hlt
  have := hfirst.1 (a : ℝ) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  linarith

/-- **The one-move landing.**  The cascade from `1/n` lands, and every fixed point it reaches is `1/n + 1/(nq)`. -/
theorem one_move_landing {n : ℕ} (hn : 4 ≤ n) (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (h1 : 1 ∈ A) {q k : ℕ}
    (hqA : q ∈ A) (hqk : q = n * k) (hk : 1 ≤ k) (hmax : ∀ a ∈ A, a ≤ q)
    (hres : ∀ a ∈ A, a ≠ q → 1 ≤ a % n ∧ a % n ≤ n - 2) :
    GlobalIsolation.Isolated n (ds A) ∧
      ∀ N : ℕ, move n (ds A) ((move n (ds A))^[N] (1 / (n * 1))) = (move n (ds A))^[N] (1 / (n * 1)) →
        (move n (ds A))^[N] (1 / (n * 1)) = 1 / n + 1 / (n * q) := by
  obtain ⟨hc, hb⟩ := one_move hn A h1 hqA hqk hk hmax hres
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hA q hqA
  exact landing_of_first (by omega) A hA h1 (by positivity) hc hb

/-- **The two-move landing.** -/
theorem two_move_landing {n : ℕ} (hn : 4 ≤ n) (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (h1 : 1 ∈ A) {q p k : ℕ}
    (hqA : q ∈ A) (hpA : p ∈ A) (hqk : q = n * k) (hk : 1 ≤ k) (hpq : p + 1 = q)
    (hres : ∀ a ∈ A, a ≠ q → a ≠ p → a < p ∧ 1 ≤ a % n ∧ a % n ≤ n - 3) :
    GlobalIsolation.Isolated n (ds A) ∧
      ∀ N : ℕ, move n (ds A) ((move n (ds A))^[N] (1 / (n * 1))) = (move n (ds A))^[N] (1 / (n * 1)) →
        (move n (ds A))^[N] (1 / (n * 1)) = 1 / n + 2 / (n * p) := by
  obtain ⟨hc, hb⟩ := two_move hn A h1 hqA hpA hqk hk hpq hres
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hA p hpA
  exact landing_of_first (by omega) A hA h1 (by positivity) hc hb

/-- The note's order-six example `(1, 2, 3, 8, 12)`: the cascade lands at `13/72`. -/
theorem one_move_six : GlobalIsolation.Isolated 6 (ds {1, 2, 3, 8, 12}) ∧
    ∀ N : ℕ, move 6 (ds {1, 2, 3, 8, 12}) ((move 6 (ds {1, 2, 3, 8, 12}))^[N] (1 / (6 * 1))) =
        (move 6 (ds {1, 2, 3, 8, 12}))^[N] (1 / (6 * 1)) →
      (move 6 (ds {1, 2, 3, 8, 12}))^[N] (1 / (6 * 1)) = 13 / 72 := by
  have h := one_move_landing (n := 6) (q := 12) (k := 2) (by norm_num) {1, 2, 3, 8, 12}
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at h
  refine ⟨h.1, fun N hN => ?_⟩
  rw [h.2 N hN]; norm_num

/-- The note's order-six example `(1, 2, 8, 11, 12)`: the cascade lands at `13/66`. -/
theorem two_move_six : GlobalIsolation.Isolated 6 (ds {1, 2, 8, 11, 12}) ∧
    ∀ N : ℕ, move 6 (ds {1, 2, 8, 11, 12}) ((move 6 (ds {1, 2, 8, 11, 12}))^[N] (1 / (6 * 1))) =
        (move 6 (ds {1, 2, 8, 11, 12}))^[N] (1 / (6 * 1)) →
      (move 6 (ds {1, 2, 8, 11, 12}))^[N] (1 / (6 * 1)) = 13 / 66 := by
  have h := two_move_landing (n := 6) (q := 12) (p := 11) (k := 2) (by norm_num) {1, 2, 8, 11, 12}
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
  simp only [Nat.cast_ofNat] at h
  refine ⟨h.1, fun N hN => ?_⟩
  rw [h.2 N hN]; norm_num

/-- **The mirror.**  Readings with a common period `P`: clear at `t` iff clear at `P − t`. -/
theorem mirror {n : ℕ} {a P t : ℝ} (hP : ∃ z : ℤ, a * P = z) :
    (n : ℝ)⁻¹ ≤ circDist (a * (P - t)) ↔ (n : ℝ)⁻¹ ≤ circDist (a * t) := by
  obtain ⟨z, hz⟩ := hP
  have : a * (P - t) = -(a * t) + z := by rw [← hz]; ring
  rw [this, circDist_add_int_ag, circDist_neg_ag]

/-- **The deletion filter** (E1085).  Order `n − 1` and a common divisor `g > 1` of every reading but one, `q`,
with `g ∤ q`: the readings are lonely at some positive instant. -/
theorem deletion_filter {n : ℕ} (hn : 4 ≤ n) (hlow : ExistenceAtN (n - 1)) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hcard : A.card ≤ n - 1) {q g : ℕ} (hqA : q ∈ A) (hg : 1 < g)
    (hdvd : ∀ a ∈ A, a ≠ q → g ∣ a) (hgq : ¬ g ∣ q) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ A, (n : ℝ)⁻¹ ≤ circDist ((a : ℝ) * t) := by
  set core : Finset ℝ := (A.erase q).image (fun a : ℕ => (a : ℝ)) with hcore
  have hcpos : ∀ d ∈ core, 0 < d := by
    intro d hd; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    exact_mod_cast hA a (Finset.mem_of_mem_erase ha)
  have hccard : core.card ≤ (n - 1) - 1 := by
    have h1 : core.card ≤ (A.erase q).card := Finset.card_image_le
    have h2 := Finset.card_erase_of_mem hqA
    omega
  obtain ⟨s, hs, hl⟩ := hlow core hcpos hccard
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hn0 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hweak : (n : ℝ)⁻¹ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hn1]; apply inv_anti₀ (by linarith); linarith
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hper : ∀ d ∈ core, ∃ z : ℤ, d * (1 / g) = z := by
    intro d hd; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨c, hc⟩ := hdvd a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
    refine ⟨c, ?_⟩; rw [hc]; push_cast; field_simp
  have hsafe : ∀ d ∈ core, (n : ℝ)⁻¹ ≤ circDist (d * s) := fun d hd => le_trans hweak (hl d hd)
  have hqd : 0 < circDist ((q : ℝ) * (1 / g)) := by
    have hnn : 0 ≤ circDist ((q : ℝ) * (1 / g)) := by
      unfold circDist
      exact le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one ((q : ℝ) * (1 / g))])
    rcases hnn.lt_or_eq with h | h
    · exact h
    exfalso
    have hf : Int.fract ((q : ℝ) * (1 / g)) = 0 := by
      unfold circDist at h
      have h0 := Int.fract_nonneg ((q : ℝ) * (1 / g))
      have h1 := Int.fract_lt_one ((q : ℝ) * (1 / g))
      rcases min_eq_iff.mp h.symm with ⟨h', -⟩ | ⟨h', -⟩
      · exact h'
      · linarith
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hf
    apply hgq
    have : (q : ℝ) = g * z := by rw [hz]; field_simp
    have hzZ : (q : ℤ) = g * z := by exact_mod_cast this
    exact Int.natCast_dvd_natCast.mp ⟨z, hzZ⟩
  obtain ⟨m, -, hcore', hq'⟩ := PeriodicEscape.periodic_escape hn core hper hsafe hqd
  refine ⟨s + m * (1 / g), by positivity, fun a ha => ?_⟩
  by_cases haq : a = q
  · subst haq; exact hq'
  · exact hcore' (a : ℝ) (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨haq, ha⟩, rfl⟩)

end LRC.SpecN.ResidueVacancy
