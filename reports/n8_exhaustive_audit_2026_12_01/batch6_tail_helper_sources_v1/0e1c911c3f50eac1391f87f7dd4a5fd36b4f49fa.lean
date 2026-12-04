import Fresh.TailSlowWidth
import Fresh.TailStructuralReduction
import Fresh.TailPrefixCompute

namespace Fresh.FiniteRelations

open Set Fresh.TailStrip49

/-- The interior of a nondegenerate clear cell gives strict clearance
for each positive reading. At an equality with a lap, moving slightly
toward that lap would violate clearance. -/
theorem strict_of_interior_cell {d L U : ℝ} (hd : 0 < d) (hLU : L < U)
    (clear : ∀ R ∈ Icc L U, (1/8:ℝ) ≤ distInt (d*(R/8))) :
    (1/8:ℝ) < distInt (d*((L+U)/2/8)) := by
  let R := (L+U)/2
  have hL : L < R := by dsimp [R]; linarith
  have hU : R < U := by dsimp [R]; linarith
  let z := round (d*(R/8))
  have hc := clear R ⟨hL.le,hU.le⟩
  change (1/8:ℝ) ≤ |d*(R/8)-(z:ℝ)| at hc
  change (1/8:ℝ) < |d*(R/8)-(z:ℝ)|
  by_contra! h
  have he := le_antisymm h hc
  have hpos : 0 < (1:ℝ)/d := by positivity
  rcases le_total (z:ℝ) (d*(R/8)) with hz | hz
  · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at he
    let e := min ((R-L)/2) (1/d)
    have he0 : 0 < e := lt_min (by linarith) hpos
    have hl : e ≤ (R-L)/2 := min_le_left _ _
    have hu : e*d ≤ 1 := (le_div_iff₀ hd).mp (min_le_right _ _)
    have hc' := (clear (R-e) ⟨by linarith, by linarith⟩).trans
      (Fresh.Cascade.distInt_le _ z)
    have hd0 := mul_pos hd he0
    exact (not_lt_of_ge hc') (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)
  · rw [abs_of_nonpos (sub_nonpos.mpr hz)] at he
    let e := min ((U-R)/2) (1/d)
    have he0 : 0 < e := lt_min (by linarith) hpos
    have hl : e ≤ (U-R)/2 := min_le_left _ _
    have hu : e*d ≤ 1 := (le_div_iff₀ hd).mp (min_le_right _ _)
    have hc' := (clear (R+e) ⟨by linarith, by linarith⟩).trans
      (Fresh.Cascade.distInt_le _ z)
    have hd0 := mul_pos hd he0
    exact (not_lt_of_ge hc') (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)

private theorem strictSixPrefix_of_retained {B : ℝ}
    (retained : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → g 5 ≤ B →
      ∃ L U : ℝ, InBandCell L U ∧ L < U ∧
        ∀ j, j ≠ 6 → ∀ R ∈ Icc L U, (1/8 : ℝ) ≤ distInt (g j * (R/8))) :
    StrictSixPrefix B := by
  classical
  intro r low high
  let s : Fin 5 → ℝ := r ∘ Tuple.sort r
  have hs : Monotone s := Tuple.monotone_sort r
  let g : Fin 7 → ℝ := ![1,s 0,s 1,s 2,s 3,s 4,B]
  have hg : Monotone g := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact low _
    · exact hs (by decide : (0:Fin 5) ≤ 1)
    · exact hs (by decide : (1:Fin 5) ≤ 2)
    · exact hs (by decide : (2:Fin 5) ≤ 3)
    · exact hs (by decide : (3:Fin 5) ≤ 4)
    · exact high _
  obtain ⟨L,U,hW,hLU,hslow⟩ := retained g rfl hg (high _)
  refine ⟨(L+U)/2/8, ?_, ?_⟩
  · rcases hW.2.2.2 with h | h
    · exact Or.inl ⟨by linarith [hW.1], by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith [hW.2.2.1]⟩
  · intro i
    let j := (Tuple.sort r).symm i
    have hj : (j.castSucc.succ : Fin 7) ≠ 6 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    have coord (k : Fin 5) : g k.castSucc.succ = s k := by
      fin_cases k <;> rfl
    have he : g j.castSucc.succ = r i := by
      have hh : s j = r i := by simp [s, j]
      exact (coord j).trans hh
    apply strict_of_interior_cell (zero_lt_one.trans_le (low i)) hLU
    simpa only [he] using hslow j.castSucc.succ hj

/-- The original width table gives strict clearance through 51. -/
theorem strictSixPrefix51 : StrictSixPrefix 51 := by
  apply strictSixPrefix_of_retained
  intro g pin ordered cap
  obtain ⟨L,U,hW,width,slow⟩ := retainedCell_of_capped_width_check
    slowCap51WidthCheck (by decide : 0 < 64) pin ordered cap cap
  exact ⟨L,U,hW,by linarith,slow⟩

private theorem prefixRoot_mem {cap : ℕ} {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (bound : g 5 ≤ cap) :
    ∃ a b c d e : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧
      e ≤ (cap+1)/2 ∧ inBox (prefixRoot cap a b c d e) g := by
  let k (i : Fin 5) : ℕ := ⌊(g (coordinate i) + 1)/2⌋₊
  have low (i : Fin 5) : 1 ≤ g (coordinate i) := by
    rw [← pin]
    exact ordered (by omega)
  have high (i : Fin 5) : g (coordinate i) ≤ cap :=
    (ordered (by decide +revert : coordinate i ≤ 5)).trans bound
  have mono : Monotone k := by
    intro i j hij
    apply Nat.floor_mono
    have h := ordered (show coordinate i ≤ coordinate j from Nat.add_le_add_right hij 1)
    linarith
  have hk (i : Fin 5) : 1 ≤ k i := by
    apply (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr
    norm_num
    linarith [low i]
  have capK (i : Fin 5) : k i ≤ (cap+1)/2 := by
    have h := Nat.floor_le (show 0 ≤ (g (coordinate i)+1)/2 by linarith [low i])
    change (k i : ℝ) ≤ (g (coordinate i)+1)/2 at h
    have h' : (2 * k i : ℕ) ≤ cap+1 := by
      exact_mod_cast (show (2 : ℝ) * k i ≤ (cap : ℝ)+1 by linarith [high i])
    omega
  refine ⟨k 0,k 1,k 2,k 3,k 4,hk 0,mono (by decide),mono (by decide),
    mono (by decide),mono (by decide),capK 4,?_⟩
  intro i
  have faces :
      (((prefixRoot cap (k 0) (k 1) (k 2) (k 3) (k 4)).lo i : ℕ) : ℝ) =
        (((2*k i-1 : ℕ) * scale : ℕ) : ℝ) ∧
      (((prefixRoot cap (k 0) (k 1) (k 2) (k 3) (k 4)).hi i : ℕ) : ℝ) =
        ((min cap (2*k i+1) * scale : ℕ) : ℝ) := by fin_cases i <;> exact ⟨rfl,rfl⟩
  have hfloor := Nat.floor_le (show 0 ≤ (g (coordinate i)+1)/2 by linarith [low i])
  have hceil := Nat.lt_floor_add_one ((g (coordinate i)+1)/2)
  change (k i : ℝ) ≤ (g (coordinate i)+1)/2 at hfloor
  change (g (coordinate i)+1)/2 < (k i : ℝ)+1 at hceil
  rw [faces.1, faces.2]
  push_cast [Nat.cast_sub (show 1 ≤ 2*k i by have := hk i; omega)]
  have scaleNonneg : (0 : ℝ) ≤ scale := by positivity
  have hlo : (2 : ℝ)*k i-1 ≤ g (coordinate i) := by linarith
  have hhi : g (coordinate i) ≤ min (cap : ℝ) (2*k i+1) :=
    le_min (high i) (by linarith)
  exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_right hlo scaleNonneg,
    by simpa [mul_comm] using mul_le_mul_of_nonneg_right hhi scaleNonneg⟩

/-- Soundness of the sorted prefix replay, before choosing a point in the cell. -/
theorem retainedCell_of_prefix_check {cap den depth : ℕ}
    (hden : 0 < den) (checked : checkPrefix cap den depth = true)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (bound : g 5 ≤ cap) :
    ∃ L U : ℝ, InBandCell L U ∧ 1/(den : ℝ) ≤ U-L ∧
      ∀ j, j ≠ 6 → ∀ R ∈ Icc L U, (1/8 : ℝ) ≤ distInt (g j * (R/8)) := by
  obtain ⟨a,b,c,d,e,ha,hab,hbc,hcd,hde,he,hbox⟩ := prefixRoot_mem pin ordered bound
  have inRange {x y z : ℕ} (h₁ : x ≤ y) (h₂ : y ≤ z) :
      y ∈ List.range' x (z+1-x) := List.mem_range'_1.mpr ⟨h₁, by omega⟩
  have group := List.all_eq_true.mp checked e
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [checkPrefixGroup, List.all_eq_true] at group
  have rootChecked := group a (List.mem_range'_1.mpr ⟨ha, by omega⟩)
    b (inRange hab (hbc.trans (hcd.trans hde))) c (inRange hbc (hcd.trans hde))
    d (inRange hcd hde)
  exact coverWith_sound (fun _ cert mem => retainedCell_of_widthCover hden pin cert mem)
    depth _ rootChecked hbox

/-- Soundness of the four-dimensional replay for the five slow readings. -/
theorem retainedCell_of_fivePrefix_check {cap den depth : ℕ}
    (hden : 0 < den) (checked : checkFivePrefix cap den depth = true)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (bound : g 4 ≤ cap) :
    ∃ L U : ℝ, InBandCell L U ∧ 1/(den : ℝ) ≤ U-L ∧
      ∀ j : Fin 7, j.val < 5 → ∀ R ∈ Icc L U,
        (1/8 : ℝ) ≤ distInt (g j * (R/8)) := by
  let f : Fin 7 → ℝ := ![1,1,g 1,g 2,g 3,g 4,g 6]
  have hf : Monotone f := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact le_rfl
    · change 1 ≤ g 1
      rw [← pin]
      exact ordered (by decide)
    · exact ordered (show (1 : Fin 7) ≤ 2 by decide)
    · exact ordered (show (2 : Fin 7) ≤ 3 by decide)
    · exact ordered (show (3 : Fin 7) ≤ 4 by decide)
    · exact ordered (show (4 : Fin 7) ≤ 6 by decide)
  obtain ⟨a,b,c,d,e,ha,hab,hbc,hcd,hde,he,hbox⟩ :=
    prefixRoot_mem (g := f) rfl hf bound
  have inRange {x y z : ℕ} (h₁ : x ≤ y) (h₂ : y ≤ z) :
      y ∈ List.range' x (z+1-x) := List.mem_range'_1.mpr ⟨h₁, by omega⟩
  have hroot : inBox (fivePrefixRoot cap b c d e) f := by
    intro i
    by_cases hi : i = 0
    · subst i
      change (↑((2*1-1)*scale : ℕ) : ℝ) ≤ (scale : ℝ)*1 ∧
        (scale : ℝ)*1 ≤ (scale : ℝ)
      simp
    · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hlt := i.isLt
      have alternatives : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases alternatives with h | h | h | h <;>
        simpa [inBox, fivePrefixRoot, prefixRoot, hi, h] using hbox i
  have group : checkFivePrefixGroup cap den depth e = true := by
    unfold checkFivePrefix at checked
    rw [List.all_map] at checked
    exact List.all_eq_true.mp checked e
      (List.mem_reverse.mpr (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  simp only [checkFivePrefixGroup, List.all_eq_true] at group
  have rootChecked := group b (inRange (ha.trans hab) (hbc.trans (hcd.trans hde)))
    c (inRange hbc (hcd.trans hde)) d (inRange hcd hde)
  obtain ⟨L,U,hW,width,slow⟩ :=
    coverWith_sound (fun _ cert mem => retainedCell_of_widthCover hden (g := f) rfl cert mem)
      depth _ rootChecked hroot
  refine ⟨L,U,hW,width,fun j hj R hR => ?_⟩
  fin_cases j
  · simpa [f, pin] using slow 0 (by decide) R hR
  · exact slow 2 (by decide) R hR
  · exact slow 3 (by decide) R hR
  · exact slow 4 (by decide) R hR
  · exact slow 5 (by decide) R hR
  · norm_num at hj
  · norm_num at hj

/-- A width replay on sorted prefix boxes certifies strict clearance over
the entire real prefix domain, including repeated readings and face boundaries. -/
theorem strictSixPrefix_of_checked {cap den depth : ℕ}
    (hden : 0 < den) (checked : checkPrefix cap den depth = true) :
    StrictSixPrefix cap := by
  apply strictSixPrefix_of_retained
  intro g pin ordered bound
  obtain ⟨L,U,hW,width,slow⟩ := retainedCell_of_prefix_check hden checked pin ordered bound
  have hp : (0 : ℝ) < den := by exact_mod_cast hden
  exact ⟨L,U,hW,by linarith [show (0 : ℝ) < 1/den by positivity],slow⟩

#print axioms strictSixPrefix51
#print axioms strictSixPrefix_of_checked

end Fresh.FiniteRelations
