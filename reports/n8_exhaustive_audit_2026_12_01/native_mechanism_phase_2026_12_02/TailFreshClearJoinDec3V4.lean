import TailFreshClearEntryDec3V2
import TailFreshClearAtESelectorDec3V4

/-! Join the accepted normalized-entry theorem with the independently staged
actual selector tree. This module is intentionally a wrapper over those
checked components; root owns compilation and any final interface repair. -/
namespace N8Review.TailFreshClearJoinDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshClearEntryDec3V2
open N8Review.TailFreshClearAtESelectorDec3V4

/-- In the fresh-f-at-C, c-clear-at-E branch, the actual E selector is either
an outsider immediately or b; if b is selected, the checked selector theorem
returns an outsider at F, G, or H along the actual move chain. -/
theorem normalized_fresh_clear_branch (g : Fin 7 → ℝ)
    (pin : g 0=1) (ordered : Monotone g) (noBand : ¬SavedBandClearPoint g)
    {b c f : ℝ} (hbmem : b∈Finset.univ.image g) (hcmem : c∈Finset.univ.image g)
    (hfmem : f∈Finset.univ.image g)
    (hfreshC : ¬InWay f (nextOpening c (nextOpening b (1/8))))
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
    OutsiderAt (Finset.univ.image g) b c f E ∨
      ∃ F, F=nextOpening b E ∧ IsMove (Finset.univ.image g) E F ∧
        (OutsiderAt (Finset.univ.image g) b c f F ∨
          (InWay c F ∧ ∃ G, G=nextOpening c F ∧
            IsMove (Finset.univ.image g) F G ∧
            (OutsiderAt (Finset.univ.image g) b c f G ∨
              ∃ H, H=nextOpening b G ∧ IsMove (Finset.univ.image g) G H ∧
                OutsiderAt (Finset.univ.image g) b c f H))) := by
  classical
  let ds := Finset.univ.image g
  let B := nextOpening b (1/8)
  let C := nextOpening c B
  let D := nextOpening b C
  let E := nextOpening f D
  have hentry := fresh_clear_entry g pin ordered noBand hbmem hcmem hfmem
    hphase hslow hwbT hmTB hwcB hmBC hwbC hmCD hwfD hmDE hclearcE
  rcases hentry with ⟨hcLarge,hbLarge,hElo,hEhi,hDbound,h,hmem,hnc,hnf,hn1,hwE,hmE⟩
  have hno := saved_noBand_supplies_first_clear_exclusion g noBand
  have hmin : ∀ s : ℝ, s ∈ ds → (1 : ℝ) ≤ s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    simpa only [pin] using ordered (Fin.zero_le i)
  have hfpos : 0<f := by linarith [hmin f hfmem]
  by_cases hbset : h=b
  · subst h
    let F := nextOpening b E
    have hF : F=nextOpening b E := rfl
    have hmEF : IsMove ds E F := by
      change IsMove ds E (nextOpening b E)
      change IsMove ds E (nextOpening b E) at hmE
      exact hmE
    have hwbE : InWay b E := hwE
    have hchain := b_selected_at_E_clear_c_forces_outsider
      hno (by linarith [hbLarge]) (by linarith [hcLarge]) hfpos
      hbLarge hcLarge hslow hwcB rfl hwbC rfl hwfD rfl hfreshC hclearcE
      hwbE hmEF hF hElo hEhi
    exact Or.inr ⟨F,rfl,hmEF,by simpa [ds,B,C,D,E,F] using hchain⟩
  · have houtsider : OutsiderAt ds b c f E := by
      exact ⟨h,hmem,by exact hbset,hnc,hnf,hn1,hwE,by simpa [ds,B,C,D,E] using hmE⟩
    exact Or.inl houtsider

#print axioms normalized_fresh_clear_branch
end N8Review.TailFreshClearJoinDec3V4
