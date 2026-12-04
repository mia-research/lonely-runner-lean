import Fresh.FilterAssemblyPerBoxV2
import Fresh.TailStrip49Cover
import Fresh.ChainBoxCompute

namespace Fresh.ChainBoxReplay

open Fresh Set Fresh.Cascade
open Fresh.FilterAssembly Fresh.FilterAssemblyPerBox Fresh.FilterAssemblyPerBoxV2

private def InFaces (box : Faces) (g : Fin 7 → ℝ) : Prop :=
  ∀ i : Fin 6, (box.lo i : ℝ) ≤ TailStrip49.scale * g i.succ ∧
    TailStrip49.scale * g i.succ ≤ box.hi i

private theorem accept_sound {box : Faces} {g : Fin 7 → ℝ}
    (h : accept box = true) (bounds : InFaces box g) (pin : g 0 = 1) :
    BandNoCarve.BandClearPoint g := by
  obtain ⟨cell, _, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨_, _, hd₀, hd₁, hw⟩ := TailStrip49.window_sound hc.1
  refine ⟨TailStrip49.time cell.lo, hw.1, hw.2.1.trans hw.2.2.1,
    hw.2.2.2.imp (hw.2.1.trans ·) id, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [pin, TailStrip49.clearAt_R_iff]
    rcases hw.2.2.2 with h | h
    · exact ⟨0, by norm_num; exact ⟨hw.1, hw.2.1.trans h⟩⟩
    · exact ⟨1, by norm_num; exact ⟨h, hw.2.1.trans hw.2.2.1⟩⟩
  · exact TailStrip49.face_sound hd₀ hd₁ (hc.2 j (List.mem_finRange j))
      (bounds j) ⟨le_rfl, hw.2.1⟩

private theorem cover_sound (depth : Nat) {box : Faces} {g : Fin 7 → ℝ}
    (h : cover box depth = true) (bounds : InFaces box g) (pin : g 0 = 1) :
    BandNoCarve.BandClearPoint g := by
  induction depth generalizing box with
  | zero =>
    by_cases hc : accept box = true
    · exact accept_sound hc bounds pin
    · simp [cover, hc] at h
  | succ n ih =>
    by_cases hc : accept box = true
    · exact accept_sound hc bounds pin
    simp only [cover, hc, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
    let i := widest box
    rcases le_total ((TailStrip49.scale : ℝ)*g i.succ) (mid box i : ℝ) with hl | hr
    · apply ih h.1
      intro j
      by_cases he : j=i
      · subst j
        simpa [left, show widest box = i from rfl] using And.intro (bounds i).1 hl
      · simpa [left, show widest box = i from rfl, he] using bounds j
    · apply ih h.2
      intro j
      by_cases he : j=i
      · subst j
        simpa [right, show widest box = i from rfl] using And.intro hr (bounds i).2
      · simpa [right, show widest box = i from rfl, he] using bounds j

private theorem root_sound (centers : List Int) (g : Fin 7 → ℝ)
    (hface : ∀ i : Fin 6, let k := centers[i.val]?.getD 1
      (((max (2*k-1) 2 : ℤ):ℝ)/2 ≤ g i.succ) ∧
      g i.succ ≤ (((2*k+1 : ℤ):ℝ)/2))
    (hcenter : ∀ i : Fin 6, 1 ≤ centers[i.val]?.getD 1) :
    InFaces (root centers) g := by
  intro i
  let k := centers[i.val]?.getD 1
  have hf := hface i
  have hk : 1 ≤ k := hcenter i
  change (((max (2*k-1) 2).toNat * (TailStrip49.scale/2) : ℕ):ℝ) ≤
    TailStrip49.scale * g i.succ ∧
    TailStrip49.scale * g i.succ ≤ (((2*k+1).toNat * (TailStrip49.scale/2) : ℕ):ℝ)
  push_cast
  have hlo : (((max (2*k-1) 2).toNat : ℕ):ℝ) = ((max (2*k-1) 2:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ max (2*k-1) 2 by omega)
  have hhi : (((2*k+1).toNat : ℕ):ℝ) = ((2*k+1:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2*k+1 by omega)
  rw [hlo,hhi]
  change (((max (2*k-1) 2:ℤ):ℝ)*4194304 ≤ 8388608*g i.succ) ∧
    (8388608*g i.succ ≤ (((2*k+1):ℤ):ℝ)*4194304)
  constructor <;> linarith only [hf.1,hf.2]

set_option maxHeartbeats 0 in
private theorem chainRootsChecked :
    chainBoxes.all (fun centers => cover (root centers) 42) = true := by
  native_decide

private theorem sortedCenters (centers : List Int) (hc : centers ∈ chainBoxes) :
    (1 :: centers).SortedLE := by
  have h : chainBoxes.all (fun c => decide ((1 :: c).Pairwise (· ≤ ·))) = true := by
    native_decide
  exact List.sortedLE_iff_pairwise.mpr (of_decide_eq_true (List.all_eq_true.mp h centers hc))

/-- The pinned chain boxes all contain a witness in one of the two windows. -/
theorem chainBoxSoundPinned : ChainBoxSoundPinned := by
  classical
  intro n hrange hchain g hface hpin
  obtain ⟨centers,hcenters,hm⟩ := hchain
  let p := Tuple.sort n
  let f : Fin 7 → ℝ := g ∘ p
  have hp : (List.ofFn (n ∘ p)).Perm (1 :: centers) := by
    apply (Equiv.Perm.ofFn_comp_perm p n).trans
    apply Multiset.coe_eq_coe.mp
    simpa only [boxMS,Finset.val_univ_fin,List.ofFn_eq_map,Multiset.map_coe] using hm
  have he := hp.eq_of_sortedLE (Tuple.monotone_sort n).sortedLE_ofFn
    (sortedCenters centers hcenters)
  have hget (i : Fin 6) : centers[i.val]? = some (n (p i.succ)) := by
    have h := congrArg (fun l : List ℤ => l[i.succ.val]?) he.symm
    dsimp only at h
    rw [List.getElem?_eq_getElem (show i.succ.val < (List.ofFn (n ∘ p)).length by
      rw [List.length_ofFn]; exact i.succ.isLt)] at h
    rw [List.getElem_ofFn] at h
    exact h
  have hn (i : Fin 6) : n (p i.succ) = centers[i.val]?.getD 1 := by
    rw [hget i]
    rfl
  obtain ⟨j,hj⟩ := hpin
  have hnj : n j = 1 := by
    have h := (hface j).1
    rw [hj] at h
    unfold FaceLo at h
    have h' : ((max (2*n j-1) 2:ℤ):ℝ) ≤ 2 := by linarith
    have h'' : max (2*n j-1) 2 ≤ 2 := by exact_mod_cast h'
    have h₂ := (le_max_left (2*n j-1) 2).trans h''
    have h₁ : n j ≤ 1 := by omega
    exact le_antisymm h₁ (hrange j).1
  have hrest : ∀ k ∈ centers, (1:ℤ) < k := by
    have h : chainBoxes.all (fun c => c.all fun k => decide ((1:ℤ) < k)) = true := by
      native_decide
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h centers hcenters) k hk)
  have hz : p.symm j = 0 := by
    by_contra hne
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hne
    have hpi : p i.succ = j := by rw [hi, p.apply_symm_apply]
    have hmem : n (p i.succ) ∈ centers := List.mem_of_getElem? (hget i)
    exact (not_lt_of_ge (by rw [hpi,hnj])) (hrest _ hmem)
  have pin : f 0 = 1 := by
    have hpj : p 0 = j := by rw [← hz, p.apply_symm_apply]
    simpa [f,hpj] using hj
  have bounds := root_sound centers f (fun i => by
    have hf := hface (p i.succ)
    rw [show FaceLo n (p i.succ) = ((max (2*(centers[i.val]?.getD 1)-1) 2:ℤ):ℝ)/2 by
      unfold FaceLo; rw [hn i],
      show FaceHi n (p i.succ) = (((2*(centers[i.val]?.getD 1)+1):ℤ):ℝ)/2 by
      unfold FaceHi; rw [hn i]] at hf
    exact hf) (fun i => by rw [← hn i]; exact (hrange _).1)
  obtain ⟨R,hR₁,hR₁₅,hW,hclear⟩ :=
    cover_sound 42 (List.all_eq_true.mp chainRootsChecked centers hcenters) bounds pin
  have hclear' (i : Fin 7) : (1/8:ℝ) ≤ distInt (g i*(R/8)) := by
    simpa [f] using hclear (p.symm i)
  rcases hW with h | h
  · left
    apply (notCarve_witness g).mpr
    exact ⟨R/8,by linarith,by linarith,
      (Fresh.Certs.lonelyAt_image g _).mpr hclear'⟩
  · exact Or.inr ⟨R,h,hR₁₅,hclear'⟩

#print axioms chainBoxSoundPinned

set_option maxHeartbeats 0 in
private theorem insideRootsChecked : checkRoots 17 42 = true := by
  native_decide

/-- A successful finite replay covers the full real domain through its cap. -/
theorem clearPoint_of_checked_cap {cap depth : ℕ}
    (hcap : 1 ≤ cap) (replay : checkRoots cap depth = true) (g : Fin 7 → ℝ) (pin : g 0 = 1) (ordered : Monotone g)
    (bounds : ∀ i, 1 ≤ g i ∧ g i ≤ cap) : BandNoCarve.BandClearPoint g := by
  let k (i : Fin 6) : ℕ := min cap ⌊g i.succ+1/2⌋₊
  have kmono : Monotone k := by
    intro i j hij
    exact min_le_min_left _ (Nat.floor_mono (add_le_add (ordered (Fin.succ_le_succ_iff.mpr hij)) le_rfl))
  have klo (i : Fin 6) : 1 ≤ k i := by
    apply le_min hcap
    apply (Nat.le_floor_iff' (by decide : (1:ℕ) ≠ 0)).mpr
    norm_num
    linarith [(bounds i.succ).1]
  have khi (i : Fin 6) : k i ≤ cap := min_le_left _ _
  let a := k 0
  let b := k 1
  let c := k 2
  let d := k 3
  let e := k 4
  let f := k 5
  have hab : a ≤ b := kmono (by decide : (0:Fin 6) ≤ 1)
  have hbc : b ≤ c := kmono (by decide : (1:Fin 6) ≤ 2)
  have hcd : c ≤ d := kmono (by decide : (2:Fin 6) ≤ 3)
  have hde : d ≤ e := kmono (by decide : (3:Fin 6) ≤ 4)
  have hef : e ≤ f := kmono (by decide : (4:Fin 6) ≤ 5)
  have ha : 1 ≤ a := klo 0
  have hf : f ≤ cap := khi 5
  have h := replay
  simp only [checkRoots,checkFirst,List.all_eq_true] at h
  have range {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ cap) :
      y ∈ List.range' x (cap+1-x) := List.mem_range'_1.mpr ⟨hxy, by omega⟩
  have checked := h a (range ha (khi 0)) b (range hab (khi 1))
    c (range hbc (khi 2)) d (range hcd (khi 3)) e (range hde (khi 4)) f (range hef hf)
  have get (i : Fin 6) : ([a,b,c,d,e,f] : List ℤ)[i.val]?.getD 1 = (k i:ℤ) := by
    fin_cases i <;> rfl
  apply cover_sound depth checked _ pin
  apply root_sound
  · intro i
    dsimp only
    rw [get i]
    have hx := bounds i.succ
    have floorLe := Nat.floor_le (show 0 ≤ g i.succ+1/2 by linarith [hx.1])
    have floorLt := Nat.lt_floor_add_one (g i.succ+1/2)
    have lower : (k i : ℝ) - 1/2 ≤ g i.succ := by
      have hm : (k i:ℝ) ≤ (⌊g i.succ+1/2⌋₊:ℕ) := by
        exact_mod_cast (min_le_right cap ⌊g i.succ+1/2⌋₊)
      linarith
    have upper : g i.succ ≤ (k i:ℝ)+1/2 := by
      dsimp [k]
      rcases le_total cap ⌊g i.succ+1/2⌋₊ with h | h
      · rw [min_eq_left h]
        linarith [hx.2]
      · rw [min_eq_right h]
        linarith
    push_cast
    constructor
    · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      exact max_le (by linarith) (by linarith [hx.1])
    · linarith
  · intro i
    rw [get i]
    exact_mod_cast klo i

theorem clearPoint_of_cap17 (g : Fin 7 → ℝ) (pin : g 0 = 1) (ordered : Monotone g)
    (bounds : ∀ i, 1 ≤ g i ∧ g i ≤ 17) : BandNoCarve.BandClearPoint g :=
  clearPoint_of_checked_cap (by decide) insideRootsChecked g pin ordered bounds

/-- The entire inside branch of the cascade assembly follows from the
two-window checker. -/
theorem allLandBelow17_of_cap17 {v : Fin 8 → ℝ} (hv : IsArrangement v)
    {j : Fin 8} {m : ℝ} (hm : IsDmin v j m)
    (cap : ∀ d ∈ disparitySet v j, d ≤ 17*m) :
    Fresh.FilterSkeleton.CascadeLandsBelow17 (disparitySet v j) m := by
  obtain ⟨g,n,hn,hface,himage⟩ := coverTuple hv hm cap
  have hpin := pin_of_cover hv hm himage
  have hm0 := Fresh.Cascade.disparitySet_pos hv j m hm.1
  have hg (i : Fin 7) : 1 ≤ g i ∧ g i ≤ 17 := by
    have hmem : g i ∈ Finset.image (fun d => d / m) (disparitySet v j) := by
      rw [← himage]
      exact Finset.mem_image_of_mem g (Finset.mem_univ i)
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hmem
    rw [← he]
    exact ⟨(le_div_iff₀ hm0).mpr (by simpa using hm.2 hd),
      (div_le_iff₀ hm0).mpr (cap d hd)⟩
  let σ := Tuple.sort g
  let f := g ∘ σ
  have ordered : Monotone f := Tuple.monotone_sort g
  obtain ⟨i,hi⟩ := hpin
  have pin : f 0 = 1 := by
    apply le_antisymm _ (hg (σ 0)).1
    calc
      f 0 ≤ f (σ.symm i) := ordered (Fin.zero_le _)
      _ = 1 := by simpa [f] using hi
  obtain ⟨R,hL,hU,hW,clear⟩ := clearPoint_of_cap17 f pin ordered (fun i => hg (σ i))
  apply cascadeLandsBelow17_of_clearPoint hv hm R hL hU hW
  apply clear_of_image himage
  intro i
  simpa [f] using clear (σ.symm i)

/-- The band and tail suffice once inside coverage has been replayed. -/
theorem filterAssembly_of_band_and_tail (band : OutsideBelow17) (tail : TailBelow17) :
    LonelyRunnerEight := by
  apply Fresh.FilterSkeleton.lonelyRunnerEight_of_allLandBelow17
  intro v hv j m hm
  by_cases h17 : ∀ d ∈ disparitySet v j, d ≤ 17*m
  · exact allLandBelow17_of_cap17 hv hm h17
  by_cases h49 : ∀ d ∈ disparitySet v j, d ≤ 49*m
  · push Not at h17
    exact band v hv j m hm h17 h49
  · push Not at h49
    exact tail v hv j m hm h49

#print axioms filterAssembly_of_band_and_tail

#print axioms clearPoint_of_cap17

end Fresh.ChainBoxReplay
