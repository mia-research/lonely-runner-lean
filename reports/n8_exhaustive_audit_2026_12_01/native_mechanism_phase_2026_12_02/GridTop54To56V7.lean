import Fresh.Framework
import Fresh.Cascade
import Fresh.Localisation
import Fresh.Grid

/-! Packet A: a checked-framework application to the explicit grid-top family.
This report module proves only the subject-zero cascade/isolation statement for
these seven differences. It does not claim closure of a larger tail family. -/

namespace N8Review.GridTop54To56

noncomputable section

open Fresh Fresh.Cascade Fresh.Localisation

def gridTopOffset (q : ℝ) : Fin 8 → ℝ :=
  ![0, 1, 3, 4, 5, 7, 18, q]

def gridTopSpeed (a q : ℝ) (i : Fin 8) : ℝ := a + gridTopOffset q i

def gridTopReadings (q : ℝ) : Finset ℝ :=
  (Finset.univ.erase (0 : Fin 8)).image (gridTopOffset q)

def gridTopIndex54 : Fin 8 → ℤ :=
  ![0, 1, 3, 4, 5, 7, 18, 54]

#print axioms gridTopOffset
#print axioms gridTopSpeed
#print axioms gridTopReadings
#print axioms gridTopIndex54

theorem gridTopOffset_zero (q : ℝ) : gridTopOffset q 0 = 0 := by
  simp [gridTopOffset]

#print axioms gridTopOffset_zero

theorem gridTopOffset_nonneg {q : ℝ} (hq : 54 ≤ q) (i : Fin 8) : 0 ≤ gridTopOffset q i := by
  fin_cases i <;> simp [gridTopOffset, Fin.cases] <;> linarith

#print axioms gridTopOffset_nonneg

theorem gridTopOffset_injective {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    Function.Injective (gridTopOffset q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [gridTopOffset, Fin.cases] at hij ⊢ <;>
    norm_num at hij ⊢ <;> nlinarith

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
  apply Finset.image_congr
  intro i hi
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hzero : gridTopOffset q 0 = 0 := gridTopOffset_zero q
  have ho := gridTopOffset_nonneg hqlo i
  change |gridTopSpeed a q i - gridTopSpeed a q 0| = gridTopOffset q i
  dsimp [gridTopSpeed]
  rw [hzero]
  rw [show a + gridTopOffset q i - (a + 0) = gridTopOffset q i by ring]
  exact abs_of_nonneg ho

#print axioms gridTopDisparities

theorem gridTopReadings_explicit (q : ℝ) :
    gridTopReadings q = ({1, 3, 4, 5, 7, 18, q} : Finset ℝ) := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    fin_cases i
    · exact False.elim ((Finset.mem_erase.mp hi).1 rfl)
    all_goals simp [gridTopOffset]
  · intro hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨6, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩
    · exact Finset.mem_image.mpr ⟨7, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, by simp [gridTopOffset]⟩

#print axioms gridTopReadings_explicit

theorem gridTopDmin {a q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    IsDmin (gridTopSpeed a q) 0 1 := by
  unfold IsDmin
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
  fin_cases i <;> fin_cases j <;>
    simp [gridTopIndex54, Fin.cases] at hij ⊢ <;> norm_num at hij ⊢

#print axioms gridTop54CompleteResidues

theorem gridTop54GlobalIsolation {a : ℝ} (ha : 0 < a) :
    GloballyIsolatedAt (gridTopSpeed a 54) (1 / 8) := by
  have hgrid : ∀ j : Fin 8, gridTopSpeed a 54 j = a + (gridTopIndex54 j : ℝ) * 1 := by
    intro j
    fin_cases j <;> simp [gridTopSpeed, gridTopOffset, gridTopIndex54, Fin.cases] <;> norm_num
  have hav : IsArrangement (gridTopSpeed a 54) := gridTopArrangement ha (by norm_num) (by norm_num)
  simpa using Fresh.gridGlobalIsolation (gridTopSpeed a 54) 1 a gridTopIndex54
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
    refine Or.inl ⟨?_, rfl⟩
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 1 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 3 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 4 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 5 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 7 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_prefix 18 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_start_q hqlo hqhi)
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
  have hqB : q * gridTopB q = 57 / 8 := by
    dsimp [gridTopB]
    field_simp
  have key : ∀ (j : Fin 8) (c : ℝ) (N : ℤ), gridTopOffset q j = c →
      (N : ℝ) + 1 / 8 ≤ c * gridTopB q → c * gridTopB q ≤ (N : ℝ) + 7 / 8 →
      (1 / 8 : ℝ) ≤ distInt (gridTopOffset q j * gridTopB q) := by
    intro j c N hj h1 h2
    rw [hj]
    exact clear_of_window N h1 h2
  fin_cases i
  · exact (hi0 rfl).elim
  · exact key _ 1 0 (by simp [gridTopOffset]) (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact key _ 3 0 (by simp [gridTopOffset]) (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact key _ 4 0 (by simp [gridTopOffset]) (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact key _ 5 0 (by simp [gridTopOffset]) (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact (hi7 rfl).elim
  · exact key _ 18 2 (by simp [gridTopOffset]) (by push_cast; nlinarith) (by push_cast; nlinarith)
  · exact key _ q 7 (by simp [gridTopOffset]) (by push_cast; rw [hqB]; norm_num)
      (by push_cast; rw [hqB]; norm_num)

#print axioms gridTop_clear_B_except7

theorem gridTop_B_reader7_active {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    InWay 7 (gridTopB q) := by
  have hb1 := gridTopB_lower (le_of_lt hqlo) hqhi
  have hb2 := gridTopB_upper (le_of_lt hqlo) hqhi
  have hlow : (7 : ℝ) / 8 < 7 * gridTopB q := by linarith
  have hhigh : 7 * gridTopB q < (9 : ℝ) / 8 := by linarith
  have hnear : |7 * gridTopB q - ((1 : ℤ) : ℝ)| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> push_cast <;> linarith
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 1) hnear

#print axioms gridTop_B_reader7_active

theorem gridTop_B_reader7_opening {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    nextOpening 7 (gridTopB q) = 9 / 56 := by
  have hb1 := gridTopB_lower (le_of_lt hqlo) hqhi
  have hb2 := gridTopB_upper (le_of_lt hqlo) hqhi
  have hlow : (7 : ℝ) / 8 < 7 * gridTopB q := by linarith
  have hhigh : 7 * gridTopB q < (9 : ℝ) / 8 := by linarith
  have hnear : |7 * gridTopB q - ((1 : ℤ) : ℝ)| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> push_cast <;> linarith
  rw [nextOpening_eq hnear]
  norm_num

#print axioms gridTop_B_reader7_opening

theorem gridTop_start_move {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    IsMove (gridTopReadings q) (1 / 8) (gridTopB q) := by
  have hnear : |q * (1 / 8) - ((7 : ℤ) : ℝ)| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hqway : InWay q (1 / 8) := lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 7) hnear
  have hopen : nextOpening q (1 / 8) = gridTopB q := by
    rw [nextOpening_eq hnear]
    dsimp [gridTopB]
    field_simp
    ring
  refine Or.inr ⟨q, ?_, hqway, hopen.symm, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨7, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
    simp [gridTopOffset]
  · intro d hd hdway
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 1 (by simp)) hdway)))
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 3 (by simp)) hdway)))
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 4 (by simp)) hdway)))
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 5 (by simp)) hdway)))
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 7 (by simp)) hdway)))
    · exact (False.elim (by simpa [gridTopOffset] using (not_lt_of_ge (gridTop_clear_start_prefix 18 (by simp)) hdway)))
    · simpa [gridTopOffset] using (le_of_eq hopen)

#print axioms gridTop_start_move

theorem gridTop_start_step {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (1 / 8) = gridTopB q := by
  exact (isMove_unique (gridTop_start_move hqlo hqhi) (isMove_step _ _)).symm

#print axioms gridTop_start_step

theorem gridTop_B_step {q : ℝ} (hqlo : 55 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (gridTopB q) = 9 / 56 := by
  have hq54 : (54 : ℝ) ≤ q := by linarith
  have hopen := gridTop_B_reader7_opening (by linarith) hqhi
  have hmove : IsMove (gridTopReadings q) (gridTopB q) (9 / 56) := by
    refine Or.inr ⟨7, ?_, gridTop_B_reader7_active (by linarith) hqhi, hopen.symm, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨5, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩, ?_⟩
      simp [gridTopOffset]
    · intro d hd hdway
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      fin_cases i
      · exact (hi0 rfl).elim
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 1 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 2 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 3 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 4 (by decide) (by decide)) hdway))
      · simpa [gridTopOffset] using (le_of_eq hopen)
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 6 (by decide) (by decide)) hdway))
      · exact (False.elim (not_lt_of_ge (gridTop_clear_B_except7 hq54 hqhi 7 (by decide) (by decide)) hdway))
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_B_step

theorem gridTop_clear_C_except18 (i : Fin 8) (hi0 : i ≠ 0) (hi18 : i ≠ 6) :
    (1 / 8 : ℝ) ≤ distInt (gridTopOffset 54 i * (9 / 56)) := by
  fin_cases i
  · exact (hi0 rfl).elim
  · apply clear_of_window 0 <;> norm_num [gridTopOffset]
  · apply clear_of_window 0 <;> norm_num [gridTopOffset]
  · apply clear_of_window 0 <;> norm_num [gridTopOffset]
  · apply clear_of_window 0 <;> norm_num [gridTopOffset]
  · apply clear_of_window 1 <;> norm_num [gridTopOffset]
  · exact (hi18 rfl).elim
  · apply clear_of_window 8 <;> norm_num [gridTopOffset]

#print axioms gridTop_clear_C_except18

theorem gridTop_C_reader18_active : InWay 18 (9 / 56) := by
  have hnear : |(18 : ℝ) * (9 / 56) - ((3 : ℤ) : ℝ)| < 1 / 8 := by norm_num
  exact lt_of_le_of_lt (Fresh.Cascade.distInt_le _ 3) hnear

#print axioms gridTop_C_reader18_active

theorem gridTop_C_reader18_opening : nextOpening 18 (9 / 56) = 25 / 144 := by
  have hnear : |(18 : ℝ) * (9 / 56) - ((3 : ℤ) : ℝ)| < 1 / 8 := by norm_num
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

theorem gridTop_clear_C_prefix (d : ℝ) (hd : d ∈ ({1, 3, 4, 5, 7} : Finset ℝ)) :
    (1 / 8 : ℝ) ≤ distInt (d * (9 / 56)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 0 (by norm_num) (by norm_num)
  · exact clear_of_window 1 (by norm_num) (by norm_num)

#print axioms gridTop_clear_C_prefix

theorem gridTop_C_step {q : ℝ} (hqlo : 54 < q) (hqhi : q ≤ 56) :
    step (gridTopReadings q) (9 / 56) = 25 / 144 := by
  have hopen := gridTop_C_reader18_opening
  have hmove : IsMove (gridTopReadings q) (9 / 56) (25 / 144) := by
    refine Or.inr ⟨18, ?_, gridTop_C_reader18_active, hopen.symm, ?_⟩
    · rw [gridTopReadings_explicit]
      simp
    · intro d hd hdway
      rw [gridTopReadings_explicit] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | hqd
      · exact False.elim (not_lt_of_ge (gridTop_clear_C_prefix 1 (by simp)) hdway)
      · exact False.elim (not_lt_of_ge (gridTop_clear_C_prefix 3 (by simp)) hdway)
      · exact False.elim (not_lt_of_ge (gridTop_clear_C_prefix 4 (by simp)) hdway)
      · exact False.elim (not_lt_of_ge (gridTop_clear_C_prefix 5 (by simp)) hdway)
      · exact False.elim (not_lt_of_ge (gridTop_clear_C_prefix 7 (by simp)) hdway)
      · exact le_of_eq hopen
      · rw [hqd] at hdway ⊢
        by_cases hqlow : q ≤ 497 / 9
        · exact False.elim (not_lt_of_ge (gridTop_clear_C_q_low (by linarith) hqhi hqlow) hdway)
        · have hqhigh : 497 / 9 < q := lt_of_not_ge hqlow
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
    refine Or.inl ⟨?_, rfl⟩
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    fin_cases i
    · exact (hi0 rfl).elim
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 1 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 3 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 4 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 5 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 7 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_prefix q 18 (by simp))
    · simpa only [gridTopOffset, InWay] using not_lt_of_ge (gridTop_clear_end_q hqlo hqhi)
  exact (isMove_unique hmove (isMove_step _ _)).symm

#print axioms gridTop_end_fixed

theorem gridTop_start_lonely {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 55) :
    LonelyAt (gridTopReadings q) (1 / 8) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  fin_cases i
  · exact (hi0 rfl).elim
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 1 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 3 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 4 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 5 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 7 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_prefix 18 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_start_q hqlo hqhi

#print axioms gridTop_start_lonely

theorem gridTop_end_lonely {q : ℝ} (hqlo : 54 ≤ q) (hqhi : q ≤ 56) :
    LonelyAt (gridTopReadings q) (25 / 144) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  fin_cases i
  · exact (hi0 rfl).elim
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 1 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 3 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 4 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 5 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 7 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_prefix q 18 (by simp)
  · simpa [gridTopOffset] using gridTop_clear_end_q hqlo hqhi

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
    · simp [gridTopOffset]
      linarith) ).2 (gridTop_start_lonely hqlo hqhi)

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
    rw [gridTop_C_step (by linarith) hqhi] at h
    exact h
  · have h := isMove_step (gridTopReadings q) (25 / 144)
    rw [gridTop_end_fixed (by linarith) hqhi] at h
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
      gridTop_C_step (by linarith) hqhi, gridTop_end_fixed hqlo hqhi,
      hedges.1, hedges.2.1, hedges.2.2.1, hedges.2.2.2⟩

#print axioms gridTopCascadeApplication

end
end N8Review.GridTop54To56
