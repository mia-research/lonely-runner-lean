import Fresh.Localisation

namespace Fresh.FiniteRelations

open Set

private theorem strict_clear_between_lap_edges {x : ℝ} (k : ℤ)
    (hleft : (k : ℝ)+1/8 < x) (hright : x < (k : ℝ)+7/8) :
    (1/8 : ℝ) < distInt x := by
  change (1/8 : ℝ) < |x-(round x : ℝ)|
  rcases le_or_gt (round x) k with hl | hr
  · have hz : (round x : ℝ) ≤ k := by exact_mod_cast hl
    exact (show (1/8 : ℝ) < x-(round x : ℝ) by linarith).trans_le (le_abs_self _)
  · have hz : (k : ℝ)+1 ≤ (round x : ℝ) := by exact_mod_cast (show k+1 ≤ round x by omega)
    exact (show (1/8 : ℝ) < -(x-(round x : ℝ)) by linarith).trans_le (neg_le_abs _)

private theorem strict_replacement_after_lap {a b d : ℝ} (hd : 0 < d)
    (hab : a < b) (k : ℤ) (ha : d*a < (k : ℝ)+7/8)
    (hb : (k : ℝ)+1/8 < d*b) :
    ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t) := by
  let L := max (d*a) ((k : ℝ)+1/8)
  let U := min (d*b) ((k : ℝ)+7/8)
  have hLU : L < U := by
    apply max_lt
    · exact lt_min (mul_lt_mul_of_pos_left hab hd) ha
    · exact lt_min hb (by linarith)
  obtain ⟨x, hxL, hxU⟩ := exists_between hLU
  have ha := (le_max_left _ _).trans_lt hxL
  have hb := hxU.trans_le (min_le_left _ _)
  have hleft := (le_max_right _ _).trans_lt hxL
  have hright := hxU.trans_le (min_le_right _ _)
  have ht : d*(x/d) = x := mul_div_cancel₀ _ hd.ne'
  refine ⟨x/d, ⟨(lt_div_iff₀ hd).mpr (by simpa [mul_comm] using ha),
    (div_lt_iff₀ hd).mpr (by simpa [mul_comm] using hb)⟩, ?_⟩
  rw [ht]
  exact strict_clear_between_lap_edges k hleft hright

/-- Failure on an open interval requires one closed blocking lap to
contain its entire closure. This also handles exact endpoint contact. -/
theorem no_strict_replacement_iff_lap {a b d : ℝ} (hd : 0 < d) (hab : a < b) :
    (¬ ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t)) ↔
      ∃ k : ℤ, (k : ℝ)-1/8 ≤ d*a ∧ d*b ≤ (k : ℝ)+1/8 := by
  constructor
  · intro failed
    let k : ℤ := ⌊d*a+1/8⌋
    have hk : (k : ℝ) ≤ d*a+1/8 := Int.floor_le _
    have hk' : d*a+1/8 < (k : ℝ)+1 := Int.lt_floor_add_one _
    refine ⟨k, by linarith, ?_⟩
    by_contra! h
    exact failed (strict_replacement_after_lap hd hab k (by linarith) h)
  · rintro ⟨k, hl, hu⟩ ⟨t, ht, clear⟩
    have hnear : |d*t-(k : ℝ)| ≤ 1/8 := by
      have hlo := mul_lt_mul_of_pos_left ht.1 hd
      have hhi := mul_lt_mul_of_pos_left ht.2 hd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact clear.not_ge ((Fresh.Localisation.distInt_le _ k).trans hnear)

/-- A retained open interval longer than a single blocked lap absorbs
one additional reading at strict clearance. -/
theorem strict_replacement_of_width {a b d : ℝ} (hd : 0 < d)
    (width : 1/4 < d*(b-a)) :
    ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t) := by
  have hab : a < b := sub_pos.mp (pos_of_mul_pos_right
    (by linarith : 0 < d*(b-a)) hd.le)
  by_contra failed
  obtain ⟨k, hl, hu⟩ := (no_strict_replacement_iff_lap hd hab).mp failed
  linarith [mul_sub d b a]

/-- If five unpinned readings fail strict clearance, every interval
retained by four is at most one blocking-lap width of the omitted reading. -/
theorem width_le_of_failed_replacement {r : Fin 5 → ℝ} {i : Fin 5} {a b : ℝ}
    (hi : 0 < r i)
    (failed : ¬ ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t))
    (window : Ioo a b ⊆ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8))
    (retained : ∀ t ∈ Ioo a b, ∀ j, j ≠ i → (1/8 : ℝ) < distInt (r j*t)) :
    r i*(b-a) ≤ 1/4 := by
  by_contra! h
  obtain ⟨t, ht, hc⟩ := strict_replacement_of_width hi h
  apply failed
  refine ⟨t, window ht, fun j => ?_⟩
  by_cases hj : j = i
  · simpa [hj] using hc
  · exact retained t ht j hj

/-- For any deletion, a failure forces a closed blocking lap on each
open interval retained by the other readings. -/
theorem blocking_lap_of_failed_replacement {r : Fin 5 → ℝ} {i : Fin 5} {a b : ℝ}
    (hi : 0 < r i) (hab : a < b)
    (failed : ¬ ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t))
    (window : Ioo a b ⊆ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8))
    (retained : ∀ t ∈ Ioo a b, ∀ j, j ≠ i → (1/8 : ℝ) < distInt (r j*t)) :
    ∃ k : ℤ, (k : ℝ)-1/8 ≤ r i*a ∧ r i*b ≤ (k : ℝ)+1/8 := by
  apply (no_strict_replacement_iff_lap hi hab).mp
  rintro ⟨t, ht, hc⟩
  apply failed
  refine ⟨t, window ht, fun j => ?_⟩
  by_cases hj : j = i
  · simpa [hj] using hc
  · exact retained t ht j hj

/-- A closed interval of blocking phases modulo one. -/
def ClosedRejectArc (l u θ : ℝ) : Prop :=
  ∃ k : ℤ, l ≤ (k : ℝ) - θ ∧ (k : ℝ) - θ ≤ u

/-- Closed arcs of length at most one quarter have the pairwise
intersection property needed for strict replacement. -/
theorem closed_reject_arcs_pairwise_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (l u : ι → ℝ) (hwidth : ∀ i, u i - l i ≤ 1/4) :
    (∃ θ, ∀ i, ClosedRejectArc (l i) (u i) θ) ↔
      ∀ i j, ∃ θ, ClosedRejectArc (l i) (u i) θ ∧ ClosedRejectArc (l j) (u j) θ := by
  classical
  constructor
  · rintro ⟨θ,h⟩ i j
    exact ⟨θ,h i,h j⟩
  · intro h
    let a : ι := Classical.choice inferInstance
    have hlift (i : ι) : ∃ m : ℤ,
        l i-(m:ℝ) ≤ u a ∧ l a ≤ u i-(m:ℝ) := by
      obtain ⟨θ,⟨ka,hal,hau⟩,⟨ki,hil,hiu⟩⟩ := h a i
      refine ⟨ki-ka,?_⟩
      push_cast
      constructor <;> linarith
    choose m hm using hlift
    let L (i : ι) := l i-(m i:ℝ)
    let U (i : ι) := u i-(m i:ℝ)
    have hl (i : ι) : l a-1/4 ≤ L i := by
      dsimp [L]
      linarith [(hm i).2,hwidth i]
    have hu (i : ι) : U i ≤ u a+1/4 := by
      dsimp [U]
      linarith [(hm i).1,hwidth i]
    have hab (i j : ι) : L i ≤ U j := by
      obtain ⟨θ,⟨ki,hil,hiu⟩,⟨kj,hjl,hju⟩⟩ := h i j
      let x := ((ki-m i : ℤ):ℝ)-θ
      let y := ((kj-m j : ℤ):ℝ)-θ
      have hx₁ : L i ≤ x := by dsimp [L,x]; push_cast; linarith
      have hx₂ : x ≤ U i := by dsimp [U,x]; push_cast; linarith
      have hy₁ : L j ≤ y := by dsimp [L,y]; push_cast; linarith
      have hy₂ : y ≤ U j := by dsimp [U,y]; push_cast; linarith
      let n : ℤ := ki-m i-(kj-m j)
      have hn : (n:ℝ) = x-y := by dsimp [n,x,y]; push_cast; ring
      have hnlo : (-1:ℝ) < (n:ℝ) := by
        rw [hn]
        linarith [hl i,hu j,hwidth a]
      have hnhi : (n:ℝ) < 1 := by
        rw [hn]
        linarith [hl j,hu i,hwidth a]
      have h₀ : (-1:ℤ) < n := by exact_mod_cast hnlo
      have h₁ : n < (1:ℤ) := by exact_mod_cast hnhi
      have hz : n = 0 := by omega
      have he : x = y := by
        rw [hz,Int.cast_zero] at hn
        linarith
      exact hx₁.trans (he ▸ hy₂)
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) L
      ⟨a,Finset.mem_univ a⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset ι) U
      ⟨a,Finset.mem_univ a⟩
    let x := (L i+U j)/2
    have hxi : L i ≤ x := by dsimp [x]; linarith [hab i j]
    have hxj : x ≤ U j := by dsimp [x]; linarith [hab i j]
    refine ⟨-x,fun k => ⟨m k,?_⟩⟩
    have hL := (hi k (Finset.mem_univ k)).trans hxi
    have hU := hxj.trans (hj k (Finset.mem_univ k))
    dsimp [L] at hL
    dsimp [U] at hU
    constructor <;> linarith

/-- For nonempty rejection arcs, the lap-difference condition is exact
for a shared phase, including equality at either end. -/
theorem common_closed_rejection_iff_integer {l u L U : ℝ}
    (first : l ≤ u) (second : L ≤ U) :
    (∃ θ, ClosedRejectArc l u θ ∧ ClosedRejectArc L U θ) ↔
      ∃ n : ℤ, L-u ≤ (n : ℝ) ∧ (n : ℝ) ≤ U-l := by
  constructor
  · rintro ⟨θ, ⟨k, hk₁, hk₂⟩, ⟨j, hj₁, hj₂⟩⟩
    refine ⟨j-k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨n, hn₁, hn₂⟩
    let x := max l (L-(n : ℝ))
    have h₁ : l ≤ x := le_max_left _ _
    have h₂ : L-(n : ℝ) ≤ x := le_max_right _ _
    have h₃ : x ≤ u := max_le first (by linarith)
    have h₄ : x ≤ U-(n : ℝ) := max_le (by linarith) (by linarith)
    refine ⟨-x, ⟨0, ?_, ?_⟩, ⟨n, ?_, ?_⟩⟩ <;> push_cast <;> linarith

/-- On a nonempty interval, blocking strict clearance at a common phase
is exactly membership in its closed rejection arc. -/
theorem closed_reject_arc_iff {a b d θ : ℝ} (hd : 0 < d) (hab : a < b) :
    ClosedRejectArc (d*b-1/8) (d*a+1/8) θ ↔
      ¬ ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t+θ) := by
  have horder : a+θ/d < b+θ/d := by linarith
  have hmul : d*(θ/d) = θ := mul_div_cancel₀ _ hd.ne'
  have shifted : (∃ t ∈ Ioo (a+θ/d) (b+θ/d), (1/8 : ℝ) < distInt (d*t)) ↔
      ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t+θ) := by
    constructor
    · rintro ⟨t, ht, hc⟩
      refine ⟨t-θ/d, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rwa [show d*(t-θ/d)+θ = d*t by linarith [mul_sub d t (θ/d)]]
    · rintro ⟨t, ht, hc⟩
      refine ⟨t+θ/d, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rwa [mul_add, hmul]
  rw [← shifted, no_strict_replacement_iff_lap hd horder]
  constructor <;> rintro ⟨k, hl, hu⟩ <;> refine ⟨k, ?_, ?_⟩ <;>
    simp only [mul_add, hmul] at * <;> linarith

/-- Two cells suffice to refute simultaneous blocking for every phase.
A single cell can occur twice, including the case of an empty rejection arc. -/
theorem two_cells_of_no_common_closed_rejection {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℝ} (hd : 0 < d) (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (h : ¬ ∃ θ, ∀ i, ¬ ∃ t ∈ Ioo (a i) (b i),
      (1/8 : ℝ) < distInt (d*t+θ)) :
    ∃ i j, ∀ θ, ∃ t ∈ Ioo (a i) (b i) ∪ Ioo (a j) (b j),
      (1/8 : ℝ) < distInt (d*t+θ) := by
  classical
  let l (i : ι) := d*b i-1/8
  let u (i : ι) := d*a i+1/8
  have width (i : ι) : u i-l i ≤ 1/4 := by
    dsimp [l, u]
    linarith [mul_le_mul_of_nonneg_left (hab i).le hd.le]
  have pairs : ¬ ∀ i j, ∃ θ, ClosedRejectArc (l i) (u i) θ ∧
      ClosedRejectArc (l j) (u j) θ := by
    intro hp
    obtain ⟨θ, hc⟩ := (closed_reject_arcs_pairwise_iff l u width).mpr hp
    exact h ⟨θ, fun i => (closed_reject_arc_iff hd (hab i)).mp (hc i)⟩
  push Not at pairs
  obtain ⟨i,j,hij⟩ := pairs
  refine ⟨i,j,fun θ => ?_⟩
  by_contra failed
  exact hij θ ((closed_reject_arc_iff hd (hab i)).mpr
      (fun ⟨t,ht,hc⟩ => failed ⟨t,Or.inl ht,hc⟩))
    ((closed_reject_arc_iff hd (hab j)).mpr
      (fun ⟨t,ht,hc⟩ => failed ⟨t,Or.inr ht,hc⟩))

/-- If the same reading blocks both retained intervals, the difference
of its blocking laps must be an integer in the stated closed range. -/
theorem blocking_lap_difference {a b c e d : ℝ} (hd : 0 < d) (hab : a < b)
    (hce : c < e)
    (first : ¬ ∃ t ∈ Ioo a b, (1/8 : ℝ) < distInt (d*t))
    (second : ¬ ∃ t ∈ Ioo c e, (1/8 : ℝ) < distInt (d*t)) :
    ∃ n : ℤ, d*(e-a)-1/4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ d*(c-b)+1/4 := by
  obtain ⟨k, hl, hu⟩ := (no_strict_replacement_iff_lap hd hab).mp first
  obtain ⟨l, hl', hu'⟩ := (no_strict_replacement_iff_lap hd hce).mp second
  refine ⟨l-k, ?_, ?_⟩ <;> push_cast <;> linarith only [hl, hu, hl', hu']

/-- Two retained intervals force a strict witness whenever the joint
blocking-lap difference has no admissible integer. -/
theorem strict_replacement_of_lap_difference {a b c e d : ℝ} (hd : 0 < d)
    (hab : a < b) (hce : c < e)
    (noLap : ∀ n : ℤ, ¬ (d*(e-a)-1/4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ d*(c-b)+1/4)) :
    ∃ t ∈ Ioo a b ∪ Ioo c e, (1/8 : ℝ) < distInt (d*t) := by
  by_contra failed
  obtain ⟨n, hn⟩ := blocking_lap_difference hd hab hce
    (fun ⟨t, ht, hc⟩ => failed ⟨t, Or.inl ht, hc⟩)
    (fun ⟨t, ht, hc⟩ => failed ⟨t, Or.inr ht, hc⟩)
  exact noLap n hn

/-- A translated copy of a retained interval forces replacement when
the shift of the omitted reading is too far from an integer. -/
theorem strict_replacement_of_translated_cell {a b d shift : ℝ} (hd : 0 < d)
    (hab : a < b) (separated : 1/4 - d*(b-a) < distInt (d*shift)) :
    ∃ t ∈ Ioo a b ∪ Ioo (a+shift) (b+shift),
      (1/8 : ℝ) < distInt (d*t) := by
  apply strict_replacement_of_lap_difference hd hab (by linarith)
  rintro n ⟨hl, hu⟩
  have close : |d*shift-(n : ℝ)| ≤ 1/4-d*(b-a) := by
    apply abs_le.mpr
    constructor <;> linarith only [hl, hu, mul_sub d (b+shift) a,
      mul_sub d (a+shift) b, mul_add d b shift, mul_add d a shift, mul_sub d b a]
  exact separated.not_ge ((Fresh.Localisation.distInt_le _ n).trans close)

/-- The pair test applies directly to two cells retained after one deletion.
The two endpoints may come from either pinned window. -/
theorem strict_prefix_of_retained_pair {r : Fin 5 → ℝ} {i : Fin 5}
    {a b c e : ℝ} (hi : 0 < r i) (hab : a < b) (hce : c < e)
    (retained : ∀ t ∈ Ioo a b ∪ Ioo c e,
      t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8) ∧
      ∀ j, j ≠ i → (1/8 : ℝ) < distInt (r j*t))
    (noLap : ∀ n : ℤ,
      ¬ (r i*(e-a)-1/4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ r i*(c-b)+1/4)) :
    ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t) := by
  obtain ⟨t, ht, hc⟩ := strict_replacement_of_lap_difference hi hab hce noLap
  obtain ⟨win, slow⟩ := retained t ht
  refine ⟨t, win, fun j => ?_⟩
  by_cases hj : j = i
  · simpa [hj] using hc
  · exact slow j hj

private theorem strict_at_shift_of_margin {x y z margin : ℝ}
    (clear : (1/8 : ℝ)+margin ≤ distInt x)
    (drift : distInt y < margin) (phase : x+y = z) :
    (1/8 : ℝ) < distInt z := by
  let k : ℤ := round y
  let l : ℤ := round (x+y)
  have bound : distInt x ≤ distInt (x+y)+distInt y := by
    apply (Fresh.Localisation.distInt_le _ (l-k)).trans
    rw [show x-((l-k : ℤ):ℝ) = (x+y-(l:ℝ)) - (y-(k:ℝ)) by push_cast; ring]
    exact abs_sub _ _
  rw [phase] at bound
  linarith

/-- A near-period copies a buffered cell whenever the retained readings
have less phase drift than their clearance margin. -/
theorem strict_prefix_of_near_period {r : Fin 5 → ℝ} {i : Fin 5}
    {a b shift margin : ℝ} (hi : 0 < r i) (hab : a < b) (hm : 0 < margin)
    (windows : Ioo a b ∪ Ioo (a+shift) (b+shift) ⊆
      Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8))
    (retained : ∀ t ∈ Ioo a b, ∀ j, j ≠ i →
      (1/8 : ℝ)+margin ≤ distInt (r j*t))
    (drift : ∀ j, j ≠ i → distInt (r j*shift) < margin)
    (separated : 1/4 - r i*(b-a) < distInt (r i*shift)) :
    ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t) := by
  obtain ⟨t, ht, hc⟩ := strict_replacement_of_translated_cell hi hab separated
  refine ⟨t, windows ht, fun j => ?_⟩
  by_cases hj : j = i
  · simpa [hj] using hc
  rcases ht with ht | ht
  · linarith [retained t ht j hj]
  · have hbase : t-shift ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact strict_at_shift_of_margin (retained (t-shift) hbase j hj) (drift j hj) (by ring)


/-- The same lap increment governs every step when every copy is
contained in a closed blocking lap. The endpoints may coincide. -/
theorem blocked_lap_progression {d a b step : ℝ} {N : ℕ}
    (hlap : ∀ j : ℕ, j ≤ N → ∃ k : ℤ,
      (k : ℝ)-1/8 ≤ d*(a+j*step) ∧ d*(b+j*step) ≤ (k : ℝ)+1/8)
    (width : 0 ≤ d*(b-a)) :
    ∃ k : ℤ, (N : ℝ)*|d*step-(k : ℝ)| + d*(b-a) ≤ 1/4 := by
  classical
  let lap (j : ℕ) : ℤ := if hj : j ≤ N then Classical.choose (hlap j hj) else 0
  have bounds (j : ℕ) (hj : j ≤ N) :
      (lap j : ℝ)-1/8 ≤ d*(a+j*step) ∧ d*(b+j*step) ≤ (lap j : ℝ)+1/8 := by
    simpa only [lap, dif_pos hj] using Classical.choose_spec (hlap j hj)
  let k := round (d*step)
  have inc (j : ℕ) (hj : j < N) : lap (j+1)-lap j = k := by
    obtain ⟨h₀,h₁⟩ := bounds j hj.le
    obtain ⟨h₂,h₃⟩ := bounds (j+1) hj
    have hclose : |d*step - ((lap (j+1)-lap j : ℤ) : ℝ)| ≤ 1/4 := by
      rw [abs_le]
      push_cast at *
      constructor <;> linarith [mul_add d a ((j:ℝ)*step), mul_add d b ((j:ℝ)*step),
        mul_add d a (((j:ℝ)+1)*step), mul_add d b (((j:ℝ)+1)*step),
        mul_assoc d (j:ℝ) step, mul_assoc d ((j:ℝ)+1) step,
        mul_sub d b a]
    symm
    change round (d*step) = _
    rw [round_eq, Int.floor_eq_iff]
    obtain ⟨hl,hu⟩ := abs_le.mp hclose
    exact ⟨by linarith, by linarith⟩
  have progression (j : ℕ) (hj : j ≤ N) : lap j = lap 0 + (j : ℤ)*k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := inc j (by omega)
      rw [ih (by omega)] at h
      push_cast
      linarith only [h]
  obtain ⟨h₀,h₁⟩ := bounds 0 (Nat.zero_le N)
  obtain ⟨h₂,h₃⟩ := bounds N le_rfl
  rw [progression N le_rfl] at h₂ h₃
  push_cast at h₀ h₁ h₂ h₃
  simp only [zero_mul, add_zero] at h₀ h₁
  refine ⟨k, ?_⟩
  have hnorm : (N : ℝ)*|d*step-(k:ℝ)| = |(N:ℝ)*(d*step-(k:ℝ))| := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
  rw [hnorm, ← le_sub_iff_add_le, abs_le]
  constructor <;> nlinarith only [h₀,h₁,h₂,h₃,
    mul_add d a ((N:ℝ)*step), mul_add d b ((N:ℝ)*step), mul_sub d b a]

/-- Blocking every copy of a retained cell forces a single lap
increment. The entire width allowance is shared by all steps. -/
theorem blocked_cell_progression {d a b step : ℝ} {N : ℕ}
    (hd : 0 < d) (hab : a < b)
    (blocked : ∀ j : ℕ, j ≤ N →
      ¬ ∃ t ∈ Ioo (a+j*step) (b+j*step), (1/8 : ℝ) < distInt (d*t)) :
    ∃ k : ℤ, (N : ℝ)*|d*step-(k : ℝ)| + d*(b-a) ≤ 1/4 := by
  apply blocked_lap_progression _ (mul_nonneg hd.le (sub_nonneg.mpr hab.le))
  intro j hj
  exact (no_strict_replacement_iff_lap hd (by linarith)).mp (blocked j hj)

/-- If all copies stay inside the pinned windows and preserve the
retained phases, failure gives a quantitative restriction on the
omitted reading's phase increment. -/
theorem rate_restriction_of_near_period_progression {r : Fin 5 → ℝ} {i : Fin 5}
    {a b step margin : ℝ} {N : ℕ}
    (hi : 0 < r i) (hab : a < b)
    (windows : ∀ j : ℕ, j ≤ N → Ioo (a+j*step) (b+j*step) ⊆
      Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8))
    (retained : ∀ t ∈ Ioo a b, ∀ j, j ≠ i →
      (1/8 : ℝ)+margin ≤ distInt (r j*t))
    (drift : ∀ (j : ℕ), j ≤ N → ∀ k, k ≠ i → distInt (r k*(j*step)) < margin)
    (failed : ¬ ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t)) :
    ∃ k : ℤ, (N : ℝ)*|r i*step-(k : ℝ)| + r i*(b-a) ≤ 1/4 := by
  apply blocked_cell_progression hi hab
  intro j hj
  rintro ⟨t, ht, clear⟩
  apply failed
  refine ⟨t, windows j hj ht, fun k => ?_⟩
  by_cases hk : k = i
  · simpa [hk] using clear
  have hbase : t-j*step ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact strict_at_shift_of_margin (retained (t-j*step) hbase k hk)
    (drift j hj k hk) (by ring)

/-- Bounds expressed relative to a common reciprocal rate can be combined
to prove a retained cell is wider than an omitted reading's blocking lap. -/
theorem width_of_reciprocal_bounds {u v w anchor p q A B C : ℝ}
    (positive : 0 < anchor) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (lower : A*anchor ≤ u) (upper : v ≤ B*anchor)
    (omitted : w ≤ C*anchor) (slack : 0 < p*A - q*B - 2*C) :
    2*w < p*u - q*v := by
  have hl := mul_le_mul_of_nonneg_left lower hp
  have hr := mul_le_mul_of_nonneg_left upper hq
  have hs := mul_pos slack positive
  nlinarith only [hl,hr,hs,omitted]

/-- Two ratio bounds on the setters and one on the omitted reading
force replacement throughout this first-window family. -/
theorem strict_prefix_of_first_window_ratio_bounds
    {r : Fin 5 → ℝ} (positive : ∀ i, 0 < r i)
    (a : ℝ) (b : ℝ)
    (setters : a = 9/(8*r 2) ∧ b = 7/(8*r 0))
    (window : 1/8 ≤ a ∧ b ≤ 7/8)
    (faces : ∀ j : Fin 5, j ≠ 1 → ∃ k : ℤ,
      (k : ℝ)+1/8 ≤ r j*a ∧ r j*b ≤ (k : ℝ)+7/8)
    (leftRatio : 39/r 3 ≤ 23/r 0)
    (rightRatio : 55/r 2 ≤ 57/r 3)
    (omittedRatio : 31/r 1 ≤ 39/r 3) :
    ∃ t ∈ Ioo (1/8 : ℝ) (7/8), ∀ j, (1/8 : ℝ) < distInt (r j*t) := by
  have hpos : 0 < 1/r 3 := one_div_pos.mpr (positive 3)
  have hL : (39/23 : ℝ)*(1/r 3) ≤ 1/r 0 := by
    rw [show 39/r 3 = 39*(1/r 3) by ring, show 23/r 0 = 23*(1/r 0) by ring] at leftRatio
    linarith
  have hR : 1/r 2 ≤ (57/55 : ℝ)*(1/r 3) := by
    rw [show 55/r 2 = 55*(1/r 2) by ring, show 57/r 3 = 57*(1/r 3) by ring] at rightRatio
    linarith
  have hO : 1/r 1 ≤ (39/31 : ℝ)*(1/r 3) := by
    rw [show 31/r 1 = 31*(1/r 1) by ring, show 39/r 3 = 39*(1/r 3) by ring] at omittedRatio
    linarith
  have hwide : 2/r 1 < 8*(b-a) := by
    rw [setters.1, setters.2]
    rw [show 8*(7/(8*r 0)-9/(8*r 2)) = 7*(1/r 0)-9*(1/r 2) by ring,
      show 2/r 1 = 2*(1/r 1) by ring]
    exact width_of_reciprocal_bounds hpos (by norm_num) (by norm_num)
      hL hR hO (by norm_num)
  have hw : 1/4 < r 1*(b-a) := by
    have hh := (div_lt_iff₀ (positive 1)).mp hwide
    nlinarith only [hh]
  obtain ⟨t,ht,clear⟩ := strict_replacement_of_width (positive 1) hw
  refine ⟨t, ⟨window.1.trans_lt ht.1, ht.2.trans_le window.2⟩, fun j => ?_⟩
  by_cases hj : j = 1
  · simpa [hj] using clear
  · obtain ⟨k,hl,hu⟩ := faces j hj
    exact strict_clear_between_lap_edges k
      (hl.trans_lt (mul_lt_mul_of_pos_left ht.1 (positive j)))
      ((mul_lt_mul_of_pos_left ht.2 (positive j)).trans_le hu)

/-- Endpoint lists include the pinned window and one selected clear lap
per retained reading. If their intersection can always be blocked, some
pair of listed endpoints is at most one blocking width apart. This
form does not require choosing the active setters in advance. -/
theorem endpoint_pair_le_of_failed_replacement {r : Fin 5 → ℝ} {i : Fin 5}
    (hi : 0 < r i)
    (failed : ¬ ∃ t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8),
      ∀ j, (1/8 : ℝ) < distInt (r j*t))
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (lower : ι → ℝ) (upper : κ → ℝ)
    (retained : ∀ t : ℝ, (∀ a, lower a < t) → (∀ b, t < upper b) →
      t ∈ Ioo (1/8 : ℝ) (7/8) ∪ Ioo (9/8) (15/8) ∧
        ∀ j, j ≠ i → (1/8 : ℝ) < distInt (r j*t)) :
    ∃ a b, r i * (upper b - lower a) ≤ 1/4 := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ lower Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ upper Finset.univ_nonempty
  have h (t : ℝ) (ht : t ∈ Ioo (lower a) (upper b)) :=
    retained t (fun j => (ha j (Finset.mem_univ _)).trans_lt ht.1)
      (fun j => ht.2.trans_le (hb j (Finset.mem_univ _)))
  exact ⟨a, b, width_le_of_failed_replacement hi failed (fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2)⟩

#print axioms common_closed_rejection_iff_integer
#print axioms two_cells_of_no_common_closed_rejection
#print axioms endpoint_pair_le_of_failed_replacement
#print axioms strict_prefix_of_near_period
#print axioms rate_restriction_of_near_period_progression
#print axioms strict_prefix_of_retained_pair
#print axioms no_strict_replacement_iff_lap
#print axioms strict_replacement_of_width
#print axioms blocking_lap_of_failed_replacement
#print axioms strict_prefix_of_first_window_ratio_bounds

end Fresh.FiniteRelations
