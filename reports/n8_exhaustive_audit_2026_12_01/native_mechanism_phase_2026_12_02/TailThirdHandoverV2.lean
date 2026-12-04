import ComparableTailApplicationV1
import Fresh.Localisation

/-! Application of the paid capture/retention algebra to the actual residual
finite-set states. The initial max comparison supplies the missing entry
condition. No physical realization, core-clear premise or new population.
Source credit: NativeRelativeCapture.captured_window and
NativeTwoSetterPacket.old_setter_return_late; this module connects their
local reasoning to the checked normalized-tail handovers. -/
namespace N8Review.TailThirdHandover
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.ComparableTailApplication

private theorem captured_exit_data {b T : ℝ} (hb : 0<b) (hw : InWay b T) :
    ∃ J : ℤ, |b*T-(J : ℝ)|<1/8 ∧
      b*nextOpening b T=(J : ℝ)+1/8 ∧
      0<nextOpening b T-T ∧ b*(nextOpening b T-T)<1/4 := by
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have ho : b*nextOpening b T=(J : ℝ)+1/8 := by
    rw [nextOpening_eq hJ]
    field_simp
  have ht := lt_nextOpening hb hw
  have hi := abs_lt.mp hJ
  exact ⟨J,hJ,ho,by linarith,by nlinarith [hi.1]⟩

private theorem recapture_past_exit {s U V : ℝ} (hs : 0<s) (hUV : U≤V)
    (J : ℤ) (ho : s*U=(J : ℝ)+1/8) (hw : InWay s V) :
    3/4<s*(V-U) := by
  obtain ⟨K,hK⟩ := exists_near_int hw
  have hk := abs_lt.mp hK
  have hinc := mul_le_mul_of_nonneg_left hUV hs.le
  have hJK : (J : ℝ)<(K : ℝ) := by linarith [hk.2]
  have hJKi : J<K := by exact_mod_cast hJK
  have hsucc : (J : ℝ)+1≤(K : ℝ) := by exact_mod_cast (show J+1≤K by omega)
  nlinarith [hk.1]

private theorem captured_max {ds : Finset ℝ} {T U s : ℝ}
    (hm : IsMove ds T U) (hs : s∈ds) (hw : InWay s T) :
    nextOpening s T≤U := by
  rcases hm with h | ⟨b,hb,hwb,he,hmax⟩
  · exact (h.1 s hs hw).elim
  · exact hmax s hs hw

/-- An initially captured second setter has actually re-entered after its
first exit; the first max step forces a fast second reader and retains b. -/
theorem returned_second_excludes_first {ds : Finset ℝ} {T b c : ℝ}
    (hb : 0<b) (hc : 0<c) (hcm : c∈ds)
    (hwb : InWay b T) (hwc : InWay c T)
    (hm : IsMove ds T (nextOpening b T))
    (hwcB : InWay c (nextOpening b T)) :
    3*b<c ∧ ¬ InWay b (nextOpening c (nextOpening b T)) := by
  let B := nextOpening b T
  let C := nextOpening c B
  obtain ⟨J,hJ,hbB,hTB,hbd⟩ := captured_exit_data hb hwb
  obtain ⟨K,hK,hcU,hTU,hcd⟩ := captured_exit_data hc hwc
  have hUB : nextOpening c T≤B := captured_max hm hcm hwc
  have hlarge := recapture_past_exit hc hUB K hcU hwcB
  have hcTB : 3/4<c*(B-T) := by
    have hp := mul_pos hc hTU
    change b*(B-T)<1/4 at hbd
    nlinarith
  have hfast : 3*b<c := by
    by_contra hn
    have hp := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hTB.le
    change b*(B-T)<1/4 at hbd
    nlinarith
  refine ⟨hfast,?_⟩
  intro hwbC
  obtain ⟨L,hL,hcC,hBC,hcdBC⟩ := captured_exit_data hc hwcB
  have hret := recapture_past_exit hb (show B≤C by linarith) J hbB hwbC
  have hbc : b≤3*c := by linarith
  have hp := mul_le_mul_of_nonneg_right hbc hBC.le
  change c*(C-B)<1/4 at hcdBC
  change 3/4<b*(C-B) at hret
  nlinarith

/-- If the first setter is active again after c's exit, the first max
comparison forces c's ORIGINAL phase onto the exact late-clear face. -/
private theorem repeated_first_late_fresh {ds : Finset ℝ} {T b c : ℝ}
    (hb : 0<b) (hc : 0<c) (hcm : c∈ds) (hwb : InWay b T)
    (hm : IsMove ds T (nextOpening b T))
    (hwcB : InWay c (nextOpening b T))
    (hwbC : InWay b (nextOpening c (nextOpening b T))) :
    3*c<b ∧ ¬ InWay c T ∧
      ∃ K : ℤ, (K : ℝ)+19/24<c*T ∧ c*T≤(K : ℝ)+7/8 ∧
        |c*nextOpening b T-((K : ℝ)+1)|<1/8 := by
  let B := nextOpening b T
  let C := nextOpening c B
  obtain ⟨J,hJ,hbB,hTB,hbd⟩ := captured_exit_data hb hwb
  obtain ⟨L,hL,hcC,hBC,hcd⟩ := captured_exit_data hc hwcB
  have hret := recapture_past_exit hb (show B≤C by linarith) J hbB hwbC
  have hslow : 3*c<b := by
    by_contra hn
    have hp := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hBC.le
    change c*(C-B)<1/4 at hcd
    change 3/4<b*(C-B) at hret
    nlinarith
  have hdelta : c*(B-T)<1/12 := by
    have hp := mul_lt_mul_of_pos_right hslow hTB
    change b*(B-T)<1/4 at hbd
    nlinarith
  have hphase := abs_lt.mp hL
  have hlow : (L : ℝ)-5/24<c*T := by
    nlinarith [hphase.1]
  have hupper : c*T≤(L : ℝ)-1/8 := by
    by_contra hn
    have hlo : (L : ℝ)-1/8<c*T := lt_of_not_ge hn
    have hhi : c*T<(L : ℝ)+1/8 := by
      have hp := mul_pos hc hTB
      nlinarith [hphase.2]
    have hwT : InWay c T := by
      apply lt_of_le_of_lt (Fresh.Cascade.distInt_le (c*T) L)
      rw [abs_lt]
      constructor <;> linarith
    have hnear : |c*T-(L : ℝ)|<1/8 := by
      rw [abs_lt]; constructor <;> linarith
    have heq : nextOpening c T=C := by
      dsimp [C,B]
      rw [nextOpening_eq hnear,nextOpening_eq hL]
    have hmax := captured_max hm hcm hwT
    rw [heq] at hmax
    change C≤B at hmax
    linarith
  have hclear : ¬ InWay c T := by
    apply not_inWay_iff.mpr
    exact clear_of_window (L-1) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨hslow,hclear,L-1,?_,?_,?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · simpa only [Int.cast_sub,Int.cast_one,sub_add_cancel] using hL

/-- Every normalized noBand tail has a third actual maximum-selected move.
Repeating b is possible only through the late-fresh c branch; an initially
captured c instead forces a genuinely different third setter. -/
theorem normalized_tail_third_handover (g : Fin 7 → ℝ)
    (pin : g 0=1) (ordered : Monotone g) (noBand : ¬ SavedBandClearPoint g) :
    ∃ b∈Finset.univ.image g, ∃ c∈Finset.univ.image g, ∃ e∈Finset.univ.image g,
      let ds := Finset.univ.image g
      let B := nextOpening b (1/8)
      let C := nextOpening c B
      b≠c ∧ InWay b (1/8) ∧ InWay c B ∧ InWay e C ∧
      IsMove ds (1/8) B ∧ IsMove ds B C ∧ IsMove ds C (nextOpening e C) ∧
      e≠c ∧
      (InWay c (1/8) → 3*b<c ∧ ¬ InWay b C ∧ e≠b) ∧
      ((e≠b ∧ e≠c) ∨ (e=b ∧ 3*c<b ∧ ¬ InWay c (1/8) ∧
        ∃ K : ℤ, (K : ℝ)+19/24<c*(1/8) ∧ c*(1/8)≤(K : ℝ)+7/8 ∧
          |c*B-((K : ℝ)+1)|<1/8)) := by
  classical
  let ds := Finset.univ.image g
  have hpos : ∀ s∈ds, 0<s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    have hh := ordered (Fin.zero_le i)
    rw [pin] at hh
    linarith
  obtain ⟨b,hb,c,hc,hbc,hwb,hwc,hm1,hm2,hTB,hB,hBC,hC,hnb,hnc,j,hj,hjc,hwj⟩ :=
    normalized_tail_forced_two_handovers g pin ordered noBand
  let B := nextOpening b (1/8)
  let C := nextOpening c B
  obtain ⟨e,he,hwe,hm3⟩ : ∃ e∈ds, InWay e C ∧ IsMove ds C (nextOpening e C) := by
    rcases isMove_step ds C with h | ⟨e,he,hwe,heq,hmax⟩
    · exact (h.1 j hj hwj).elim
    · refine ⟨e,he,hwe,Or.inr ⟨e,he,hwe,rfl,?_⟩⟩
      simpa only [heq] using hmax
  have hec : e≠c := by intro h; subst e; exact hnc hwe
  have hreturned : InWay c (1/8) → 3*b<c ∧ ¬ InWay b C ∧ e≠b := by
    intro hwcT
    have hh := returned_second_excludes_first (hpos b hb) (hpos c hc) hc hwb hwcT hm1 hwc
    refine ⟨hh.1,hh.2,?_⟩
    intro heq; subst e; exact hh.2 hwe
  refine ⟨b,hb,c,hc,e,he,hbc,hwb,hwc,hwe,hm1,hm2,hm3,hec,hreturned,?_⟩
  by_cases heb : e=b
  · right
    have hwbC : InWay b C := heb ▸ hwe
    obtain ⟨hs,hfresh,K,hlo,hhi,hcap⟩ := repeated_first_late_fresh
      (hpos b hb) (hpos c hc) hc hwb hm1 hwc hwbC
    exact ⟨heb,hs,hfresh,K,hlo,hhi,hcap⟩
  · exact Or.inl ⟨heb,hec⟩

#print axioms captured_exit_data
#print axioms recapture_past_exit
#print axioms captured_max
#print axioms returned_second_excludes_first
#print axioms repeated_first_late_fresh
#print axioms normalized_tail_third_handover
end N8Review.TailThirdHandover
