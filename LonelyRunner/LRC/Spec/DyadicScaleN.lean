import LonelyRunner.LRC.Spec.UnitResidueWallsN

/-!
# The four φ(8) classes read at a dyadic scale: blocker counts, cluster lifting, and two
# sufficient existence theorems at order eight

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v11.md` §22.  Source: owner-supplied external notes "Three-exception dyadic window and period-crossing obstruction" and "Perfect four-way tilings and separated valuation layers" (2026-12-12), re-proved here.  Threshold `1/8`.

At scale `D = 2^k`, `M = 8D = 2^(k+3)`, the odd numerators `u` give instants `u/M`: the four φ(8)
classes read across `D` laps.  A positive integer reading `K` is clear at `u/M` iff
`D ≤ u K mod M ≤ 7D` (`Clr k K u`; `clear_of_mod` turns this into distance `≥ 1/8`).

* `card_blk_le` — along an orbit `c + ℓ a (2g)`, `a` coprime to `4p`, `ℓ < 4 p r`, at most `p r`
  positions lie in the blocked arc of the modulus `8 p g` (a quarter).
* `two_adic_split` — a nonzero integer not divisible by `2^(t+1)` is `2^s a`, `s ≤ t`, `a` odd.
* `clr_middle` — a reading of 2-adic valuation in `[k, k+2]` is clear at every odd numerator.
* `clr_shift` — a reading divisible by `2^(t+2)` keeps its position under `u ↦ u + ℓ 2^(k+1−t)`.
* `card_blocked_le` — a reading of valuation `≤ t < k` is blocked at no more than `2^t` of the
  `2^(t+2)` numerators `u + ℓ 2^(k+1−t)`.
* `lift_cluster` — a cluster of at most three readings of valuation `≤ t < k`, all other readings
  of the set either divisible by `2^(t+2)` and clear at `u`, or of valuation in `[k, k+2]`: some
  `u + ℓ 2^(k+1−t)` is clear for the whole set.
* `four_high` — every reading has valuation `≤ k+2`, at most three have valuation `< k`: lonely.
  `four_high_clr` gives the clear odd numerator itself.
* `layered` — valuations cut into clusters of at most three, each lower cluster separated from
  the ones above by an empty level: lonely.  `layered_clr` gives the clear odd numerator itself.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.DyadicScale

open LRC.SpecN.UnitResidueWalls

/-- Blocked arc of the modulus `8P`: residue in `[0, P)` or `(7P, 8P)`. -/
abbrev Blk (P x : ℤ) : Prop := x % (8 * P) < P ∨ 7 * P < x % (8 * P)

theorem blk_shift_lt {P x : ℤ} (hP : 0 < P) (h : Blk P x) : (x + P) % (8 * P) < 2 * P := by
  have hM : (0 : ℤ) < 8 * P := by linarith
  have hw0 := Int.emod_nonneg x hM.ne'
  have hw1 := Int.emod_lt_of_pos x hM
  unfold Blk at h
  rw [← Int.emod_add_emod]
  generalize x % (8 * P) = w at *
  rcases h with h | h
  · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
  · rw [show w + P = (w + P - 8 * P) + 8 * P * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by linarith)]
    linarith

/-- **A quarter of an orbit is blocked.** -/
theorem card_blk_le (p g r : ℕ) (hp : 0 < p) (hg : 0 < g) (c a : ℤ)
    (ha : IsCoprime a (4 * p : ℤ)) :
    ((Finset.range (4 * p * r)).filter
      (fun ℓ : ℕ => Blk ((p : ℤ) * g) (c + (ℓ : ℤ) * (a * (2 * g))))).card ≤ p * r := by
  classical
  set P : ℤ := (p : ℤ) * g with hP
  have hP0 : 0 < P := by positivity
  have hg2 : (0 : ℤ) < 2 * g := by positivity
  have hM : 8 * P = (4 * p : ℤ) * (2 * g) := by simp only [P]; ring
  let y : ℕ → ℤ := fun ℓ => (c + P + (ℓ : ℤ) * (a * (2 * g))) % (8 * P)
  have hy0 : ∀ ℓ, 0 ≤ y ℓ := fun ℓ => Int.emod_nonneg _ (by positivity)
  have hres : ∀ ℓ, y ℓ % (2 * g) = (c + P) % (2 * g) := by
    intro ℓ
    simp only [y]
    rw [Int.emod_emod_of_dvd _ (by rw [hM]; exact dvd_mul_left _ _),
      show c + P + (ℓ : ℤ) * (a * (2 * g)) = (c + P) + ((ℓ : ℤ) * a) * (2 * g) by ring,
      Int.add_mul_emod_self_right]
  have hlt : ∀ ℓ : ℕ, Blk P (c + (ℓ : ℤ) * (a * (2 * g))) → y ℓ < 2 * P := by
    intro ℓ h
    have := blk_shift_lt hP0 h
    simp only [y]
    rwa [show c + P + (ℓ : ℤ) * (a * (2 * g)) = c + (ℓ : ℤ) * (a * (2 * g)) + P by ring]
  let f : ℕ → ℕ × ℕ := fun ℓ => ((y ℓ / (2 * g)).toNat, ℓ / (4 * p))
  calc ((Finset.range (4 * p * r)).filter
        (fun ℓ : ℕ => Blk P (c + (ℓ : ℤ) * (a * (2 * g))))).card
      ≤ (Finset.range p ×ˢ Finset.range r).card := by
        apply Finset.card_le_card_of_injOn f
        · intro ℓ hℓ
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hℓ
          simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, f]
          constructor
          · have h1 : y ℓ / (2 * g) < p := by
              rw [Int.ediv_lt_iff_lt_mul hg2]
              have := hlt ℓ hℓ.2
              simp only [P] at this
              linarith
            have h0 : 0 ≤ y ℓ / (2 * g) := Int.ediv_nonneg (hy0 ℓ) hg2.le
            omega
          · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]; exact hℓ.1
        · intro ℓ hℓ ℓ' hℓ' hf
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hℓ hℓ'
          simp only [f, Prod.mk.injEq] at hf
          obtain ⟨h1, h2⟩ := hf
          have hq : y ℓ / (2 * g) = y ℓ' / (2 * g) := by
            have a0 : 0 ≤ y ℓ / (2 * g) := Int.ediv_nonneg (hy0 ℓ) hg2.le
            have a1 : 0 ≤ y ℓ' / (2 * g) := Int.ediv_nonneg (hy0 ℓ') hg2.le
            omega
          have hyy : y ℓ = y ℓ' := by
            rw [← Int.emod_add_mul_ediv (y ℓ) (2 * g), ← Int.emod_add_mul_ediv (y ℓ') (2 * g),
              hres, hres, hq]
          have hd : (8 * P) ∣ ((ℓ' : ℤ) - ℓ) * a * (2 * g) := by
            have := (show Int.ModEq (8 * P) (c + P + (ℓ : ℤ) * (a * (2 * g)))
              (c + P + (ℓ' : ℤ) * (a * (2 * g))) from hyy).dvd
            rw [show c + P + (ℓ' : ℤ) * (a * (2 * g)) - (c + P + (ℓ : ℤ) * (a * (2 * g)))
              = ((ℓ' : ℤ) - ℓ) * a * (2 * g) by ring] at this
            exact this
          rw [hM, mul_dvd_mul_iff_right hg2.ne'] at hd
          have h4 : ((4 * p : ℕ) : ℤ) ∣ (ℓ' : ℤ) - ℓ := by
            push_cast; exact ha.symm.dvd_of_dvd_mul_right hd
          have hmod : ℓ % (4 * p) = ℓ' % (4 * p) :=
            Int.natCast_modEq_iff.mp (Int.modEq_of_dvd h4)
          rw [← Nat.div_add_mod ℓ (4 * p), ← Nat.div_add_mod ℓ' (4 * p), h2, hmod]
    _ = p * r := by simp

/-- Clear at `u / 2^(k+3)`: residue of `u K` modulo `8 D` in `[D, 7D]`, `D = 2^k`. -/
abbrev Clr (k : ℕ) (K u : ℤ) : Prop :=
  (2 : ℤ) ^ k ≤ (u * K) % 2 ^ (k + 3) ∧ (u * K) % 2 ^ (k + 3) ≤ 7 * 2 ^ k

theorem coprime_two_pow_of_odd (n : ℕ) {u : ℤ} (hu : Odd u) : IsCoprime ((2 : ℤ) ^ n) u := by
  apply IsCoprime.pow_left
  obtain ⟨r, rfl⟩ := hu
  exact ⟨-r, 1, by ring⟩

theorem two_adic_split : ∀ (t : ℕ) (K : ℤ), K ≠ 0 → ¬ (2 : ℤ) ^ (t + 1) ∣ K →
    ∃ s : ℕ, ∃ a : ℤ, s ≤ t ∧ Odd a ∧ K = 2 ^ s * a
  | 0, K, _, h => ⟨0, K, le_rfl, Int.not_even_iff_odd.mp (fun he => h (by simpa using he.two_dvd)),
      by simp⟩
  | t + 1, K, hK, h => by
    by_cases h2 : (2 : ℤ) ∣ K
    · obtain ⟨K', rfl⟩ := h2
      have hK' : K' ≠ 0 := fun e => hK (by rw [e]; ring)
      have h' : ¬ (2 : ℤ) ^ (t + 1) ∣ K' := fun hd => h (by
        rw [pow_succ, mul_comm]; exact mul_dvd_mul_left 2 hd)
      obtain ⟨s, a, hs, ha, rfl⟩ := two_adic_split t K' hK' h'
      exact ⟨s + 1, a, by omega, ha, by ring⟩
    · exact ⟨0, K, by omega, Int.not_even_iff_odd.mp (fun he => h2 he.two_dvd), by simp⟩

/-- **Valuations `k, k+1, k+2` are clear at every odd numerator.** -/
theorem clr_middle (k : ℕ) {K u : ℤ} (hu : Odd u) (h1 : (2 : ℤ) ^ k ∣ K)
    (h2 : ¬ (2 : ℤ) ^ (k + 3) ∣ K) : Clr k K u := by
  obtain ⟨m, rfl⟩ := h1
  unfold Clr
  have hpk : (0 : ℤ) < 2 ^ k := by positivity
  have e1 : (2 : ℤ) ^ (k + 3) = 2 ^ k * 8 := by rw [pow_add]; norm_num
  have e2 : u * (2 ^ k * m) = 2 ^ k * (u * m) := by ring
  rw [e1, e2, Int.mul_emod_mul_of_pos _ _ hpk]
  have hne : (u * m) % 8 ≠ 0 := by
    intro h0
    apply h2
    have h8 : (8 : ℤ) ∣ u * m := Int.dvd_of_emod_eq_zero h0
    have hc : IsCoprime (8 : ℤ) u := by
      have := coprime_two_pow_of_odd 3 hu; norm_num at this; exact this
    obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_left h8
    exact ⟨w, by rw [e1, hw]; ring⟩
  have r0 := Int.emod_nonneg (u * m) (by norm_num : (8 : ℤ) ≠ 0)
  have r1 := Int.emod_lt_of_pos (u * m) (by norm_num : (0 : ℤ) < 8)
  generalize (u * m) % 8 = r at *
  have hr1 : 1 ≤ r := by omega
  have hr7 : r ≤ 7 := by omega
  constructor <;> nlinarith

/-- **A reading divisible by `2^(k+3)` after the step keeps its position.** -/
theorem clr_shift (k : ℕ) (K u T ℓ : ℤ) (h : (2 : ℤ) ^ (k + 3) ∣ K * T) :
    Clr k K (u + ℓ * T) ↔ Clr k K u := by
  obtain ⟨q, hq⟩ := h
  have e : (u + ℓ * T) * K % 2 ^ (k + 3) = u * K % 2 ^ (k + 3) := by
    rw [show (u + ℓ * T) * K = u * K + (ℓ * q) * 2 ^ (k + 3) by linear_combination ℓ * hq,
      Int.add_mul_emod_self_right]
  simp only [Clr, e]

/-- **A low reading is blocked at no more than a quarter of the lifted numerators.** -/
theorem card_blocked_le (t e s : ℕ) (hs : s ≤ t) (a u : ℤ) (ha : Odd a) :
    ((Finset.range (2 ^ (t + 2))).filter (fun ℓ : ℕ =>
      ¬ Clr (t + 1 + e) (2 ^ s * a) (u + (ℓ : ℤ) * 2 ^ (e + 2)))).card ≤ 2 ^ t := by
  classical
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hp : 0 < 2 ^ f := by positivity
  have hg : 0 < 2 ^ (s + e + 1) := by positivity
  have hcop : IsCoprime a (4 * ((2 ^ f : ℕ) : ℤ)) := by
    have := (coprime_two_pow_of_odd (f + 2) ha).symm
    rwa [show (4 : ℤ) * ((2 ^ f : ℕ) : ℤ) = 2 ^ (f + 2) by push_cast; ring]
  have key := card_blk_le (2 ^ f) (2 ^ (s + e + 1)) (2 ^ s) hp hg (u * (2 ^ s * a)) a hcop
  have hr : 4 * 2 ^ f * 2 ^ s = 2 ^ (s + f + 2) := by ring
  have hpr : 2 ^ f * 2 ^ s = 2 ^ (s + f) := by ring
  rw [hr, hpr] at key
  convert key using 2
  apply Finset.filter_congr
  intro ℓ _
  have eP : (((2 ^ f : ℕ) : ℤ) * ((2 ^ (s + e + 1) : ℕ) : ℤ)) = 2 ^ (s + f + 1 + e) := by
    push_cast; ring
  have eM : (8 : ℤ) * 2 ^ (s + f + 1 + e) = 2 ^ (s + f + 1 + e + 3) := by ring
  have ex : (u + (ℓ : ℤ) * 2 ^ (e + 2)) * (2 ^ s * a)
      = u * (2 ^ s * a) + (ℓ : ℤ) * (a * (2 * ((2 ^ (s + e + 1) : ℕ) : ℤ))) := by push_cast; ring
  simp only [Clr, Blk, eP, eM, ex]
  push_cast
  constructor
  · intro h; by_contra hc; push Not at hc; exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith

/-- **Cluster lifting.** -/
theorem lift_cluster {ι : Type*} [DecidableEq ι] (S G : Finset ι) (hG3 : G.card ≤ 3) (K : ι → ℤ)
    (k t e : ℕ) (hk : k = t + 1 + e) (u : ℤ) (hu : Odd u)
    (hG : ∀ j ∈ G, K j ≠ 0 ∧ ¬ (2 : ℤ) ^ (t + 1) ∣ K j)
    (hout : ∀ j ∈ S, j ∉ G → ((2 : ℤ) ^ (t + 2) ∣ K j ∧ Clr k (K j) u) ∨
      ((2 : ℤ) ^ k ∣ K j ∧ ¬ (2 : ℤ) ^ (k + 3) ∣ K j)) :
    ∃ ℓ : ℕ, ∀ j ∈ S, Clr k (K j) (u + (ℓ : ℤ) * 2 ^ (e + 2)) := by
  classical
  subst hk
  let B : ι → Finset ℕ := fun j => (Finset.range (2 ^ (t + 2))).filter (fun ℓ : ℕ =>
    ¬ Clr (t + 1 + e) (K j) (u + (ℓ : ℤ) * 2 ^ (e + 2)))
  have hB : ∀ j ∈ G, (B j).card ≤ 2 ^ t := by
    intro j hj
    obtain ⟨s, a, hs, ha, hKj⟩ := two_adic_split t (K j) (hG j hj).1 (hG j hj).2
    simp only [B]; rw [hKj]
    exact card_blocked_le t e s hs a u ha
  have hcard : (G.biUnion B).card < (Finset.range (2 ^ (t + 2))).card := by
    calc (G.biUnion B).card ≤ ∑ j ∈ G, (B j).card := Finset.card_biUnion_le
      _ ≤ G.card • 2 ^ t := Finset.sum_le_card_nsmul _ _ _ hB
      _ ≤ 3 * 2 ^ t := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hG3
      _ < 2 ^ (t + 2) := by rw [pow_add]; have : 0 < 2 ^ t := by positivity
                            omega
      _ = (Finset.range (2 ^ (t + 2))).card := by simp
  obtain ⟨ℓ, hℓ, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨ℓ, fun j hj => ?_⟩
  by_cases hjG : j ∈ G
  · have : ℓ ∉ B j := fun h => hnot (Finset.mem_biUnion.mpr ⟨j, hjG, h⟩)
    simp only [B, Finset.mem_filter, not_and] at this
    have h := this hℓ
    by_contra hc
    exact h (fun a b => hc ⟨a, b⟩)
  · rcases hout j hj hjG with ⟨hd, hc⟩ | ⟨h1, h2⟩
    · refine (clr_shift _ (K j) u _ ℓ ?_).mpr hc
      obtain ⟨w, hw⟩ := hd
      exact ⟨w, by rw [hw]; ring⟩
    · apply clr_middle _ _ h1 h2
      exact hu.add_even ⟨(ℓ : ℤ) * 2 ^ (e + 1), by ring⟩

/-- A clear numerator is a lonely instant. -/
theorem circ_of_clr (k : ℕ) {K u : ℤ} (h : Clr k K u) :
    (8 : ℝ)⁻¹ ≤ circDist ((K : ℝ) * ((u : ℝ) / 2 ^ (k + 3))) := by
  have e : ((8 : ℕ) : ℤ) * 2 ^ k = 2 ^ (k + 3) := by push_cast; ring
  have key := clear_of_mod (n := 8) (by norm_num) (b := 2 ^ k) (z := u * K) (by positivity)
    (by rw [e]; exact h.1) (by rw [e]; push_cast; norm_num; exact h.2)
  have er : (K : ℝ) * ((u : ℝ) / 2 ^ (k + 3)) = ((u * K : ℤ) : ℝ) / ((8 : ℕ) * ((2 ^ k : ℤ) : ℝ)) := by
    push_cast; ring
  rw [er]; push_cast at key ⊢; exact key

theorem odd_lift {u : ℤ} (hu : Odd u) (ℓ : ℕ) (e : ℕ) : Odd (u + (ℓ : ℤ) * 2 ^ (e + 2)) :=
  hu.add_even ⟨(ℓ : ℤ) * 2 ^ (e + 1), by ring⟩

/-- **`four_high`, with its odd numerator.**  The witness of `four_high` as a clear odd
numerator `u` at scale `2^k`. -/
theorem four_high_clr {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0)
    (k : ℕ) (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hlow : (Finset.univ.filter (fun j => ¬ (2 : ℤ) ^ k ∣ K j)).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ j, Clr k (K j) u := by
  rcases k with _ | t
  · exact ⟨1, odd_one, one_pos, fun j => clr_middle 0 (u := 1) odd_one (by simp) (htop j)⟩
  · obtain ⟨ℓ, hℓ⟩ := lift_cluster Finset.univ (Finset.univ.filter (fun j => ¬ (2 : ℤ) ^ (t + 1) ∣ K j))
      hlow K (t + 1) t 0 rfl 1 odd_one
      (fun j hj => ⟨hK j, (Finset.mem_filter.mp hj).2⟩)
      (fun j _ hj => Or.inr ⟨by simpa using hj, htop j⟩)
    exact ⟨1 + (ℓ : ℤ) * 2 ^ (0 + 2), odd_lift odd_one ℓ 0, by positivity,
      fun j => hℓ j (Finset.mem_univ j)⟩

/-- **At most three readings below the top valuation window: lonely.** -/
theorem four_high {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0) (k : ℕ)
    (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hlow : (Finset.univ.filter (fun j => ¬ (2 : ℤ) ^ k ∣ K j)).card ≤ 3) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, (8 : ℝ)⁻¹ ≤ circDist ((K j : ℝ) * θ) := by
  obtain ⟨u, -, hu0, hcl⟩ := four_high_clr K hK k htop hlow
  exact ⟨(u : ℝ) / 2 ^ (k + 3), by positivity, fun j => circ_of_clr k (hcl j)⟩

theorem cuts_anti {m : ℕ} {c : ℕ → ℕ} (hdec : ∀ i < m, c (i + 1) < c i) :
    ∀ a b, a ≤ b → b ≤ m → c b ≤ c a := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => have := hdec b (by omega); have := ih (by omega); omega

theorem cuts_le {m k : ℕ} {c : ℕ → ℕ} (hc0 : c 0 = k) (hdec : ∀ i < m, c (i + 1) < c i) :
    ∀ i, i ≤ m → c i ≤ k := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih => intro hi; have := hdec i (by omega); have := ih (by omega); omega

/-- **`layered`, with its odd numerator.** -/
theorem layered_clr {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0)
    (k m : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = k) (hcm : c m = 0) (hdec : ∀ i < m, c (i + 1) < c i)
    (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hgap : ∀ i, 0 < i → i < m → ∀ j, (2 : ℤ) ^ (c i - 1) ∣ K j → (2 : ℤ) ^ c i ∣ K j)
    (hsize : ∀ i < m, (Finset.univ.filter
      (fun j => (2 : ℤ) ^ c (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ c i ∣ K j)).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ j, Clr k (K j) u := by
  have hle := cuts_le hc0 hdec
  have claim : ∀ i, i ≤ m → ∃ u : ℤ, Odd u ∧ 0 < u ∧
      ∀ j, (2 : ℤ) ^ c i ∣ K j → Clr k (K j) u := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨1, odd_one, one_pos, fun j hj => clr_middle k odd_one (by rwa [hc0] at hj) (htop j)⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, hu, hu0, hcl⟩ := ih (by omega)
      have hlt := hdec i (by omega)
      let S := Finset.univ.filter (fun j => (2 : ℤ) ^ c (i + 1) ∣ K j)
      let G := Finset.univ.filter (fun j => (2 : ℤ) ^ c (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ c i ∣ K j)
      have hG3 : G.card ≤ 3 := hsize i (by omega)
      have finish : ∀ (t e : ℕ), k = t + 1 + e → (∀ j ∈ G, ¬ (2 : ℤ) ^ (t + 1) ∣ K j) →
          (∀ j ∈ S, j ∉ G → ((2 : ℤ) ^ (t + 2) ∣ K j ∧ Clr k (K j) u) ∨
            ((2 : ℤ) ^ k ∣ K j ∧ ¬ (2 : ℤ) ^ (k + 3) ∣ K j)) →
          ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ j, (2 : ℤ) ^ c (i + 1) ∣ K j → Clr k (K j) u := by
        intro t e hk hG hout
        obtain ⟨ℓ, hℓ⟩ := lift_cluster S G hG3 K k t e hk u hu (fun j hj => ⟨hK j, hG j hj⟩) hout
        refine ⟨u + (ℓ : ℤ) * 2 ^ (e + 2), odd_lift hu ℓ e, by positivity, fun j hj => ?_⟩
        exact hℓ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        rw [hc0] at hlt
        apply finish (k - 1) 0 (by omega)
        · intro j hj
          have := (Finset.mem_filter.mp hj).2.2
          rwa [hc0, show k = k - 1 + 1 by omega] at this
        · intro j hj hjG
          right
          have hS := (Finset.mem_filter.mp hj).2
          have : (2 : ℤ) ^ c 0 ∣ K j := by
            by_contra hc; exact hjG (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS, hc⟩)
          exact ⟨by rwa [hc0] at this, htop j⟩
      · have hci : c i < k := by
          have := cuts_anti hdec 1 i hpos (by omega)
          have h01 : c 1 < c 0 := hdec 0 (by omega)
          omega
        by_cases h1 : c i = 1
        · refine ⟨u, hu, hu0, fun j hj => hcl j ?_⟩
          exact hgap i hpos (by omega) j (by rw [h1]; simp)
        · apply finish (c i - 2) (k - c i + 1) (by omega)
          · intro j hj
            have hm := (Finset.mem_filter.mp hj).2
            intro hd
            apply hm.2
            exact hgap i hpos (by omega) j (by rwa [show c i - 2 + 1 = c i - 1 by omega] at hd)
          · intro j hj hjG
            left
            have hS := (Finset.mem_filter.mp hj).2
            have : (2 : ℤ) ^ c i ∣ K j := by
              by_contra hc; exact hjG (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS, hc⟩)
            exact ⟨by rwa [show c i - 2 + 2 = c i by omega], hcl j this⟩
  obtain ⟨u, hu, hu0, hcl⟩ := claim m le_rfl
  exact ⟨u, hu, hu0, fun j => hcl j (by rw [hcm]; simp)⟩

/-- **Layered valuations: lonely.**  Cuts `k = c 0 > c 1 > ⋯ > c m = 0`; between consecutive cuts
at most three readings; below every cut but the top one the level `c i − 1` is empty. -/
theorem layered {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0)
    (k m : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = k) (hcm : c m = 0) (hdec : ∀ i < m, c (i + 1) < c i)
    (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hgap : ∀ i, 0 < i → i < m → ∀ j, (2 : ℤ) ^ (c i - 1) ∣ K j → (2 : ℤ) ^ c i ∣ K j)
    (hsize : ∀ i < m, (Finset.univ.filter
      (fun j => (2 : ℤ) ^ c (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ c i ∣ K j)).card ≤ 3) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, (8 : ℝ)⁻¹ ≤ circDist ((K j : ℝ) * θ) := by
  obtain ⟨u, -, hu0, hcl⟩ := layered_clr K hK k m c hc0 hcm hdec htop hgap hsize
  exact ⟨(u : ℝ) / 2 ^ (k + 3), by positivity, fun j => circ_of_clr k (hcl j)⟩

end LRC.SpecN.DyadicScale
