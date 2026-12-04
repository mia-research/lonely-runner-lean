import TailFreshSlowReturnContinuationV7

/-! Normalized actual-prefix entry for the branch where fresh f exits at E,
c is clear at E, and b is active there. Reuses the paid late-phase endpoint
argument without assuming c returns at E. -/
namespace N8Review.TailFreshClearEntryDec3V2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.ComparableTailApplication N8Review.TailThirdHandover
open N8Review.TailNewReaderInteraction N8Review.TailFreshSlowReturnContinuation

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

/-- In the normalized repeated-b prefix, c-clear at the actual f-opening E
still gives the paid timing window and an actual maximum setter at E. The
setter can be b (the active branch handled separately) or an outsider. -/
theorem fresh_clear_entry (g : Fin 7 → ℝ)
    (pin : g 0=1) (ordered : Monotone g) (noBand : ¬SavedBandClearPoint g)
    {b c f : ℝ} (hbmem : b∈Finset.univ.image g) (hcmem : c∈Finset.univ.image g)
    (hfmem : f∈Finset.univ.image g)
    (hphase : ∃ K : ℤ, (K:ℝ)+19/24<c*(1/8) ∧ c*(1/8)≤(K:ℝ)+7/8)
    (hslow : 3*c<b) (hwbT : InWay b (1/8))
    (hmTB : IsMove (Finset.univ.image g) (1/8) (nextOpening b (1/8)))
    (hwcB : InWay c (nextOpening b (1/8)))
    (hmBC : IsMove (Finset.univ.image g) (nextOpening b (1/8))
      (nextOpening c (nextOpening b (1/8))))
    (hwbC : InWay b (nextOpening c (nextOpening b (1/8))))
    (hmCD : IsMove (Finset.univ.image g)
      (nextOpening c (nextOpening b (1/8)))
      (nextOpening b (nextOpening c (nextOpening b (1/8)))))
    (hwfD : InWay f (nextOpening b (nextOpening c (nextOpening b (1/8)))))
    (hmDE : IsMove (Finset.univ.image g)
      (nextOpening b (nextOpening c (nextOpening b (1/8))))
      (nextOpening f (nextOpening b (nextOpening c (nextOpening b (1/8))))))
    (hclearcE : ¬InWay c
      (nextOpening f (nextOpening b (nextOpening c (nextOpening b (1/8)))))) :
    let B := nextOpening b (1/8)
    let C := nextOpening c B
    let D := nextOpening b C
    let E := nextOpening f D
    19/3<c ∧ 19<b ∧ 1/8<E ∧ E<1/3 ∧ D<227/1064 ∧
      ∃ h∈Finset.univ.image g, h≠c ∧ h≠f ∧ h≠1 ∧ InWay h E ∧
        IsMove (Finset.univ.image g) E (nextOpening h E) := by
  classical
  let ds := Finset.univ.image g
  let B := nextOpening b (1/8)
  let C := nextOpening c B
  let D := nextOpening b C
  let E := nextOpening f D
  have hmin : ∀ s : ℝ, s ∈ ds → (1 : ℝ) ≤ s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    simpa only [pin] using ordered (Fin.zero_le i)
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  obtain ⟨b0,hb0,c0,hc0,hbc0,hwb0,hwc0,hmB0,hmC0,hTB0,hBbound0,hBC0,hCbound0,hnb0,hnc0,e0,he0,hne0,hwe0⟩ :=
    normalized_tail_forced_two_handovers g pin ordered noBand
  have hBeq : B=nextOpening b0 (1/8) := by
    dsimp [B]
    exact isMove_unique hmTB hmB0
  have hBgap : B<9/56 := by simpa [hBeq] using hBbound0
  have hBT : (1:ℝ)/8<B := by simpa [hBeq] using hTB0
  have hBClaw := opening_gap hc hwcB
  have hCDlaw := opening_gap hb hwbC
  have hDElaw := opening_gap hf hwfD
  have hBC : B<C := by dsimp [B,C]; exact sub_pos.mp hBClaw.1
  have hCD : C<D := by dsimp [B,C,D]; exact sub_pos.mp hCDlaw.1
  have hDE : D<E := by dsimp [B,C,D,E]; exact sub_pos.mp hDElaw.1
  have hEbound := late_phase_endpoint_bound
    (hmin b hbmem) (hmin c hcmem) (hmin f hfmem)
    hBgap hBT hBC hCD hDE
    hBClaw.2 hCDlaw.2 hwfD rfl hphase hslow
  have hno := saved_noBand_supplies_first_clear_exclusion g noBand
  have hElo : (1:ℝ)/8<E := by linarith [hBT,hBC,hCD,hDE]
  have hclearcE' : ¬InWay c E := by simpa [B,C,D,E] using hclearcE
  have hnext := late_phase_forces_next_max hno hf rfl hElo
    hEbound.2.2.2 hwfD
  obtain ⟨h,hh,hneF,hne1,hwh,hm⟩ : ∃ h∈ds, h≠f ∧ h≠1 ∧ InWay h E ∧
      IsMove ds E (nextOpening h E) := by simpa [ds,B,C,D,E] using hnext
  have hneC : h≠c := by
    intro heq
    subst h
    exact hclearcE' hwh
  refine ⟨hEbound.1,hEbound.2.1,hElo,hEbound.2.2.2,hEbound.2.2.1,h,hh,hneC,hneF,hne1,hwh,?_⟩
  simpa [ds,B,C,D,E] using hm

#print axioms opening_gap
#print axioms fresh_clear_entry
end N8Review.TailFreshClearEntryDec3V2
