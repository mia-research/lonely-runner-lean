import Fresh.Framework
import Fresh.Cascade
import Fresh.Localisation
import Fresh.Grid

/-! Packet A: a checked-framework application to the explicit grid-top family.
This report module proves only the subject-zero cascade/isolation statement for
these seven differences. It does not claim closure of a larger tail family. -/

namespace N8Review.GridTop54To56

open Fresh Fresh.Cascade Fresh.Localisation

def gridTopOffset (q : ℝ) : Fin 8 → ℝ :=
  Fin.cases 0 (fun j =>
    match j.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 7
    | 5 => 18
    | 6 => q
    | _ => 0)

def gridTopSpeed (a q : ℝ) (i : Fin 8) : ℝ := a + gridTopOffset q i

def gridTopReadings (q : ℝ) : Finset ℝ :=
  (Finset.univ.erase (0 : Fin 8)).image (gridTopOffset q)

def gridTopIndex54 : Fin 8 → ℤ :=
  Fin.cases 0 (fun j =>
    match j.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 7
    | 5 => 18
    | 6 => 54
    | _ => 0)

#print axioms gridTopOffset
#print axioms gridTopSpeed
#print axioms gridTopReadings
#print axioms gridTopIndex54

theorem gridTopOffset_zero (q : ℝ) : gridTopOffset q 0 = 0 := by
  simp [gridTopOffset]

#print axioms gridTopOffset_zero

theorem gridTopOffset_nonneg {q : ℝ} (hq : 54 ≤ q) (i : Fin 8) : 0 ≤ gridTopOffset q i := by
  fin_cases i <;> simp [gridTopOffset] <;> linarith

#print axioms gridTopOffset_nonneg

theorem gridTopOffset_injective {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    Function.Injective (gridTopOffset q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [gridTopOffset] at hij ⊢ <;> nlinarith

#print axioms gridTopOffset_injective

theorem gridTopArrangement {a q : ℝ} (ha : 0 < a) (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    IsArrangement (gridTopSpeed a q) := by
  constructor
  · intro i
    have ho := gridTopOffset_nonneg hqlo i
    dsimp [gridTopSpeed]
    linarith
  · intro i j hij
    apply gridTopOffset_injective hqlo hqhi
    dsimp [gridTopSpeed] at hij
    linarith

#print axioms gridTopArrangement

theorem gridTopDisparities {a q : ℝ} (hqlo : 54 ≤ q) :
    disparitySet (gridTopSpeed a q) 0 = gridTopReadings q := by
  unfold disparitySet gridTopReadings
  apply Finset.image_congr rfl
  intro i hi
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hzero : gridTopOffset q 0 = 0 := gridTopOffset_zero q
  have ho := gridTopOffset_nonneg hqlo i
  change |gridTopSpeed a q i - gridTopSpeed a q 0| = gridTopOffset q i
  dsimp [gridTopSpeed]
  rw [hzero]
  rw [show a + gridTopOffset q i - a = gridTopOffset q i by ring]
  exact abs_of_nonneg ho

#print axioms gridTopDisparities

theorem gridTopDmin {a q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    IsDmin (gridTopSpeed a q) 0 1 := by
  rw [gridTopDisparities hqlo]
  constructor
  · change (1 : ℝ) ∈ gridTopReadings q
    apply Finset.mem_image.mpr
    refine ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
    simp [gridTopOffset]
  · intro d hd
    have hd' : d ∈ gridTopReadings q := by simpa using hd
    rcases Finset.mem_image.mp hd' with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · simp [gridTopOffset]
      linarith

#print axioms gridTopDmin

theorem gridTop54CompleteResidues : CompleteResidues gridTopIndex54 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [gridTopIndex54] at hij ⊢

#print axioms gridTop54CompleteResidues

theorem gridTop54GlobalIsolation {a : ℝ} (ha : 0 < a) :
    GloballyIsolatedAt (gridTopSpeed a 54) (1 / 8) := by
  have hgrid : ∀ j : Fin 8, gridTopSpeed a 54 j = a + (gridTopIndex54 j : ℝ) * 1 := by
    intro j
    fin_cases j <;> norm_num [gridTopSpeed, gridTopOffset, gridTopIndex54]
  have hav : IsArrangement (gridTopSpeed a 54) := gridTopArrangement ha (by norm_num) (by norm_num)
  exact Fresh.gridGlobalIsolation (gridTopSpeed a 54) 1 a gridTopIndex54
    (by norm_num) gridTop54CompleteResidues hgrid 1 (by norm_num)

#print axioms gridTop54GlobalIsolation

theorem gridTop_clear_start_prefix (d : ℝ) (hd : d ∈ (insert 1 (insert 3 (insert 4 (insert 5 (insert 7 ({18} : Finset ℝ))))))) :
    (1 / 8 : ℝ) ≤ distInt (d * (1 / 8)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 2 (by norm_num) (by norm_num)

#print axioms gridTop_clear_start_prefix

theorem gridTop_clear_start_q {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    (1 / 8 : ℝ) ≤ distInt (q * (1 / 8)) := by
  apply clear_of_window 6
  · nlinarith
  · nlinarith

#print axioms gridTop_clear_start_q

theorem gridTop_start_fixed {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    step (gridTopReadings q) (1 / 8) = 1 / 8 := by
  have hmove : IsMove (gridTopReadings q) (1 / 8) (1 / 8) := by
    apply Or.inl
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · exact not_lt_of_ge (gridTop_clear_start_prefix 1 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_prefix 3 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_prefix 4 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_prefix 5 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_prefix 7 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_prefix 18 (by simp))
    · exact not_lt_of_ge (gridTop_clear_start_q hqlo hqhi)
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_start_fixed

def gridTopB (q : ℝ) : ℝ := 57 / (8 * q)

#print axioms gridTopB

theorem gridTopB_lower {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) : 1 / 8 < gridTopB q := by
  dsimp [gridTopB]
  apply (lt_div_iff₀ (by positivity : 0 < 8 * q)).2
  nlinarith

#print axioms gridTopB_lower

theorem gridTopB_upper {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) : gridTopB q < 1 / 7 := by
  dsimp [gridTopB]
  apply (div_lt_iff₀ (by positivity : 0 < 8 * q)).2
  nlinarith

#print axioms gridTopB_upper

theorem gridTop_clear_B_except7 {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (i : Fin 8) (hi0 : i ≠ 0) (hi7 : i ≠ 5) :
    (1 / 8 : ℝ) ≤ distInt (gridTopOffset q i * gridTopB q) := by
  have hb1 := gridTopB_lower hqlo hqhi
  have hb2 := gridTopB_upper hqlo hqhi
  fin_cases i
  · exact (hi0 rfl).elim
  · apply clear_of_window 0 <;> nlinarith
  · apply clear_of_window 0 <;> nlinarith
  · apply clear_of_window 0 <;> nlinarith
  · apply clear_of_window 0 <;> nlinarith
  · exact (hi7 rfl).elim
  · apply clear_of_window 2 <;> nlinarith
  · have hqB : q * gridTopB q = 57 / 8 := by
      dsimp [gridTopB]
      field_simp
    rw [show gridTopOffset q 7 = q by simp [gridTopOffset], hqB]
    exact clear_of_window 7 (by norm_num) (by norm_num)

#print axioms gridTop_clear_B_except7

theorem gridTop_B_reader7_active {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    InWay 7 (gridTopB q) := by
  have hlow : (7 : ℝ) / 8 < 7 * gridTopB q := by
    dsimp [gridTopB]
    apply (lt_div_iff₀ (by positivity : 0 < 8 * q)).2
    nlinarith
  have hhigh : 7 * gridTopB q < (9 : ℝ) / 8 := by
    dsimp [gridTopB]
    apply (div_lt_iff₀ (by positivity : 0 < 8 * q)).2
    nlinarith
  have hnear : |7 * gridTopB q - 1| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> linarith
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 1) hnear

#print axioms gridTop_B_reader7_active

theorem gridTop_B_reader7_opening {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    nextOpening 7 (gridTopB q) = 9 / 56 := by
  have hlow : (7 : ℝ) / 8 < 7 * gridTopB q := by
    dsimp [gridTopB]
    apply (lt_div_iff₀ (by positivity : 0 < 8 * q)).2
    nlinarith
  have hhigh : 7 * gridTopB q < (9 : ℝ) / 8 := by
    dsimp [gridTopB]
    apply (div_lt_iff₀ (by positivity : 0 < 8 * q)).2
    nlinarith
  have hnear : |7 * gridTopB q - 1| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [nextOpening_eq hnear]
  norm_num

#print axioms gridTop_B_reader7_opening

theorem gridTop_start_move {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    IsMove (gridTopReadings q) (1 / 8) (gridTopB q) := by
  have hnear : |q * (1 / 8) - 7| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hqway : InWay q (1 / 8) := lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 7) hnear
  have hopen : nextOpening q (1 / 8) = gridTopB q := by
    rw [nextOpening_eq hnear]
    dsimp [gridTopB]
    field_simp
    ring
  refine Or.inr ⟨q, ?_, hqway, hopen, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨7, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
    simp [gridTopOffset]
  · intro d hd hdway
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 1 (by simp)) hdway))
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 3 (by simp)) hdway))
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 4 (by simp)) hdway))
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 5 (by simp)) hdway))
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 7 (by simp)) hdway))
    · exact (False.elim (not_lt_of_ge (gridTop_clear_start_prefix 18 (by simp)) hdway))
    · simpa [gridTopOffset] using (le_of_eq hopen)

#print axioms gridTop_start_move

theorem gridTop_start_step {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (1 / 8) = gridTopB q := by
  exact (isMove_unique (gridTop_start_move hqlo hqhi) (isMove_step _ _)).symm

#print axioms gridTop_start_step

theorem gridTop_B_step {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (gridTopB q) = 9 / 56 := by
  have hopen := gridTop_B_reader7_opening (by linarith) hqhi
  have hmove : IsMove (gridTopReadings q) (gridTopB q) (9 / 56) := by
    refine Or.inr ⟨7, ?_, gridTop_B_reader7_active hqlo hqhi, hopen, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨5, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset]
    · intro d hd hdway
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      fin_cases i
      · exact (hi0 rfl).elim
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 1 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 2 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 3 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 4 (by decide) (by decide)) hdway))
      · simpa [gridTopOffset] using (le_of_eq hopen)
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 6 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hqlo hqhi 7 (by decide) (by decide)) hdway))
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_B_step

theorem gridTop_clear_C_except18 (i : Fin 8) (hi0 : i ≠ 0) (hi18 : i ≠ 6) :
    (1 / 8 : ℝ) ≤ distInt (gridTopOffset 54 i * (9 / 56)) := by
  fin_cases i
  · exact (hi0 rfl).elim
  · apply clear_of_window 0 <;> norm_num
  · apply clear_of_window 0 <;> norm_num
  · apply clear_of_window 0 <;> norm_num
  · apply clear_of_window 0 <;> norm_num
  · apply clear_of_window 1 <;> norm_num
  · exact (hi18 rfl).elim
  · apply clear_of_window 0 <;> norm_num

#print axioms gridTop_clear_C_except18

theorem gridTop_C_reader18_active : InWay 18 (9 / 56) := by
  have hnear : |18 * (9 / 56) - 3| < 1 / 8 := by norm_num
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 3) hnear

#print axioms gridTop_C_reader18_active

theorem gridTop_C_reader18_opening : nextOpening 18 (9 / 56) = 25 / 144 := by
  have hnear : |18 * (9 / 56) - 3| < 1 / 8 := by norm_num
  rw [nextOpening_eq hnear]
  norm_num

#print axioms gridTop_C_reader18_opening

theorem gridTop_clear_C_q_low {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (hqlow : q ≤ 497 / 9) :
    (1 / 8 : ℝ) ≤ distInt (q * (9 / 56)) := by
  apply clear_of_window 8
  · nlinarith
  · nlinarith

#print axioms gridTop_clear_C_q_low

theorem gridTop_C_q_high_active {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (hqhigh : 497 / 9 < q) : InWay q (9 / 56) := by
  have hnear : |q * (9 / 56) - 9| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> nlinarith
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 9) hnear

#print axioms gridTop_C_q_high_active

theorem gridTop_C_q_high_opening {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (hqhigh : 497 / 9 < q) : nextOpening q (9 / 56) = 73 / (8 * q) := by
  have hnear : |q * (9 / 56) - 9| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [nextOpening_eq hnear]
  field_simp
  ring

#print axioms gridTop_C_q_high_opening

theorem gridTop_C_q_high_before_end {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56)
    (hqhigh : 497 / 9 < q) : 73 / (8 * q) < 25 / 144 := by
  have hqpos : 0 < 8 * q := by positivity
  apply (div_lt_iff₀ hqpos).2
  nlinarith

#print axioms gridTop_C_q_high_before_end

theorem gridTop_C_step {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (9 / 56) = 25 / 144 := by
  have hopen := gridTop_C_reader18_opening
  have hmove : IsMove (gridTopReadings q) (9 / 56) (25 / 144) := by
    refine Or.inr ⟨18, ?_, gridTop_C_reader18_active, hopen, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨6, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset]
    · intro d hd hdway
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      fin_cases i
      · exact (hi0 rfl).elim
      · exact (False.elim (not_lt_of_ge (gridTop_clear_C_except18 1 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_C_except18 2 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_C_except18 3 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_C_except18 4 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_C_except18 5 (by decide) (by decide)) hdway))
      · simpa [gridTopOffset] using (le_of_eq hopen)
      · by_cases hqlow : q ≤ 497 / 9
        · exact (False.elim (not_lt_of_ge (gridTop_clear_C_q_low (by linarith) hqhi hqlow) hdway))
        · have hqhigh : 497 / 9 < q := lt_of_not_ge hqlow
          rw [show gridTopOffset q 7 = q by simp [gridTopOffset]]
          rw [gridTop_C_q_high_opening (by linarith) hqhi hqhigh]
          exact le_of_lt (gridTop_C_q_high_before_end (by linarith) hqhi hqhigh)
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_C_step

theorem gridTop_clear_end_prefix (q : ℝ) (d : ℝ)
    (hd : d ∈ (insert 1 (insert 3 (insert 4 (insert 5 (insert 7 ({18} : Finset ℝ))))))) :
    (1 / 8 : ℝ) ≤ distInt (d * (25 / 144)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 1 (by norm_num) (by norm_num)
  · exact clear_of_window 3 (by norm_num) (by norm_num)

#print axioms gridTop_clear_end_prefix

theorem gridTop_clear_end_q {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    (1 / 8 : ℝ) ≤ distInt (q * (25 / 144)) := by
  apply clear_of_window 9
  · nlinarith
  · nlinarith

#print axioms gridTop_clear_end_q

theorem gridTop_end_fixed {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (25 / 144) = 25 / 144 := by
  have hmove : IsMove (gridTopReadings q) (25 / 144) (25 / 144) := by
    apply Or.inl
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 1 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 3 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 4 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 5 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 7 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_prefix q 18 (by simp))
    · exact not_lt_of_ge (gridTop_clear_end_q hqlo hqhi)
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_end_fixed

theorem gridTop_start_lonely {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    LonelyAt (gridTopReadings q) (1 / 8) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  fin_cases i
  · exact (hi0 rfl).elim
  · exact gridTop_clear_start_prefix 1 (by simp)
  · exact gridTop_clear_start_prefix 3 (by simp)
  · exact gridTop_clear_start_prefix 4 (by simp)
  · exact gridTop_clear_start_prefix 5 (by simp)
  · exact gridTop_clear_start_prefix 7 (by simp)
  · exact gridTop_clear_start_prefix 18 (by simp)
  · exact gridTop_clear_start_q hqlo hqhi

#print axioms gridTop_start_lonely

theorem gridTop_end_lonely {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    LonelyAt (gridTopReadings q) (25 / 144) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  fin_cases i
  · exact (hi0 rfl).elim
  · exact gridTop_clear_end_prefix q 1 (by simp)
  · exact gridTop_clear_end_prefix q 3 (by simp)
  · exact gridTop_clear_end_prefix q 4 (by simp)
  · exact gridTop_clear_end_prefix q 5 (by simp)
  · exact gridTop_clear_end_prefix q 7 (by simp)
  · exact gridTop_clear_end_prefix q 18 (by simp)
  · exact gridTop_clear_end_q hqlo hqhi

#print axioms gridTop_end_lonely

theorem gridTopPhysicalStartIsolation {a q : ℝ} (ha : 0 < a) (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    IsolatedAt (gridTopSpeed a q) 0 (1 / 8) := by
  rw [Fresh.Localisation.isolatedAt_iff, gridTopDisparities hqlo]
  exact gridTop_start_lonely hqlo hqhi

#print axioms gridTopPhysicalStartIsolation

theorem gridTopPhysicalEndIsolation {a q : ℝ} (ha : 0 < a) (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    IsolatedAt (gridTopSpeed a q) 0 (25 / 144) := by
  rw [Fresh.Localisation.isolatedAt_iff, gridTopDisparities hqlo]
  exact gridTop_end_lonely hqlo hqhi

#print axioms gridTopPhysicalEndIsolation

theorem gridTopPhysicalIsolation {a q : ℝ} (ha : 0 < a) (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    Isolation (gridTopSpeed a q) 0 := by
  exact ⟨25 / 144, by positivity, gridTopPhysicalEndIsolation ha hqlo hqhi⟩

#print axioms gridTopPhysicalIsolation

theorem gridTopFixedStartMove {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    IsMove (gridTopReadings q) (1 / 8) (1 / 8) := by
  exact (Fresh.Cascade.isMove_self_iff (by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have ho := gridTopOffset_nonneg hqlo i
    fin_cases i
    · exact (hi0 rfl).elim
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · norm_num [gridTopOffset]
    · linarith) ).2 (gridTop_start_lonely hqlo hqhi)

#print axioms gridTopFixedStartMove

theorem gridTopActualCascadeEdges {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    IsMove (gridTopReadings q) (1 / 8) (gridTopB q) ∧
    IsMove (gridTopReadings q) (gridTopB q) (9 / 56) ∧
    IsMove (gridTopReadings q) (9 / 56) (25 / 144) ∧
    IsMove (gridTopReadings q) (25 / 144) (25 / 144) := by
  constructor
  · have h := isMove_step (gridTopReadings q) (1 / 8)
    rw [gridTop_start_step hqlo hqhi] at h
    exact h
  constructor
  · have h := isMove_step (gridTopReadings q) (gridTopB q)
    rw [gridTop_B_step hqlo hqhi] at h
    exact h
  constructor
  · have h := isMove_step (gridTopReadings q) (9 / 56)
    rw [gridTop_C_step hqlo hqhi] at h
    exact h
  · have h := isMove_step (gridTopReadings q) (25 / 144)
    rw [gridTop_end_fixed hqlo hqhi] at h
    exact h

#print axioms gridTopActualCascadeEdges

theorem gridTopCascadeApplication {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    (q ≤ 55 ∧ step (gridTopReadings q) (1 / 8) = 1 / 8 ∧
      IsMove (gridTopReadings q) (1 / 8) (1 / 8)) ∨
    (55 < q ∧ step (gridTopReadings q) (1 / 8) = gridTopB q ∧
      step (gridTopReadings q) (gridTopB q) = 9 / 56 ∧
      step (gridTopReadings q) (9 / 56) = 25 / 144 ∧
      step (gridTopReadings q) (25 / 144) = 25 / 144 ∧
      IsMove (gridTopReadings q) (1 / 8) (gridTopB q) ∧
      IsMove (gridTopReadings q) (gridTopB q) (9 / 56) ∧
      IsMove (gridTopReadings q) (9 / 56) (25 / 144) ∧
      IsMove (gridTopReadings q) (25 / 144) (25 / 144)) := by
  by_cases hq : q ≤ 55
  · left
    exact ⟨hq, gridTop_start_fixed hqlo hq, gridTopFixedStartMove hqlo hq⟩
  · right
    have hq' : 55 < q := lt_of_not_ge hq
    have hedges := gridTopActualCascadeEdges hq' hqhi
    exact ⟨hq', gridTop_start_step hq' hqhi, gridTop_B_step hq' hqhi,
      gridTop_C_step hq' hqhi, gridTop_end_fixed hqlo hqhi,
      hedges.1, hedges.2.1, hedges.2.2.1, hedges.2.2.2⟩

#print axioms gridTopCascadeApplication

end N8Review.GridTop54To56

end N8Review.GridTop54To56
