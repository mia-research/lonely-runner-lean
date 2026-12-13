import LonelyRunner.LRC.Spec.MirrorCentreN
import LonelyRunner.LRC.ConstructionN.LemmaPass

/-!
# Order eight on dyadic instants: the quarter window and the union bound (E1083)

At `t = k / 2^b` with `k` odd, the speed `d = 2^v u` (`u` odd) is clear at `1/8` when
`2^b ≤ 8 (d k mod 2^b) ≤ 7·2^b` (`clear8`).

* `clear8_auto`: if `b ≤ v + 3` (and `v < b`), every odd `k` is clear.
* `blocked_card_le`: if `v + 4 ≤ b`, at most `2^(b-3)` of the odd `k < 2^b` are blocked — a quarter of the
  `2^(b-1)` odd residues.
* `exists_clear_of_three`: if at most three speeds have `v + 4 ≤ b`, some odd `k < 2^b` clears every speed.
* `lonely_of_three`: the same instant `k / 2^b` is lonely at `1/8`.

No `sorry`, no `native_decide`.
-/

set_option linter.style.longLine false

namespace LRC.DyadicUnion

open LRC.MirrorCentre

/-- Speed `d` is clear at `1/8` at the dyadic instant `k / 2^b`. -/
def clear8 (b d k : ℕ) : Prop := 2 ^ b ≤ 8 * (d * k % 2 ^ b) ∧ 8 * (d * k % 2 ^ b) ≤ 7 * 2 ^ b

instance (b d k : ℕ) : Decidable (clear8 b d k) := by unfold clear8; infer_instance

theorem pow_split {v b : ℕ} (h : v ≤ b) : (2 : ℕ) ^ b = 2 ^ v * 2 ^ (b - v) := by
  rw [← pow_add]; congr 1; omega

/-- The reading of `2^v u` at `k` is `2^v` times the reading of `u k` at level `b − v`. -/
theorem mod_split {v b : ℕ} (h : v ≤ b) (x : ℕ) :
    2 ^ v * x % 2 ^ b = 2 ^ v * (x % 2 ^ (b - v)) := by
  rw [pow_split h, Nat.mul_mod_mul_left]

/-- **Low levels are automatic.** -/
theorem clear8_auto {b v u k : ℕ} (hvb : v < b) (h3 : b ≤ v + 3) (hu : Odd u) (hk : Odd k) :
    clear8 b (2 ^ v * u) k := by
  unfold clear8
  rw [mul_assoc, mod_split hvb.le]
  set L := b - v with hL
  have hL1 : 1 ≤ L := by omega
  have hL3 : L ≤ 3 := by omega
  have hP : 2 ^ L ≤ 8 := by
    calc 2 ^ L ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hL3
      _ = 8 := by norm_num
  have hodd : Odd (u * k % 2 ^ L) := by
    have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2, ← Nat.odd_iff]
    exact hu.mul hk
  set x := u * k % 2 ^ L
  have hx1 : 1 ≤ x := hodd.pos
  have hx2 : x < 2 ^ L := Nat.mod_lt _ (by positivity)
  have hb : 2 ^ b = 2 ^ v * 2 ^ L := pow_split hvb.le
  have hv : 0 < 2 ^ v := by positivity
  constructor
  · rw [hb]; nlinarith
  · rw [hb]; nlinarith

/-- Odd numbers below `2 m` number at most `m`. -/
theorem card_odd_lt (m : ℕ) (A : Finset ℕ) (hA : ∀ r ∈ A, Odd r ∧ r < 2 * m) : A.card ≤ m := by
  have := Finset.card_le_card_of_injOn (fun r => r / 2) (s := A) (t := Finset.range m)
    (fun r hr => by
      obtain ⟨h1, h2⟩ := hA r hr
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
    (fun r hr s hs h => by
      obtain ⟨⟨i, rfl⟩, -⟩ := hA r hr; obtain ⟨⟨j, rfl⟩, -⟩ := hA s hs
      simp only at h; omega)
  simpa using this

/-- **The quarter window**, counted at level `L ≥ 4`: at most `2^(L-3)` odd residues `r < 2^L` are blocked. -/
theorem window_card {L : ℕ} (hL : 4 ≤ L) :
    ((Finset.range (2 ^ L)).filter fun r => Odd r ∧ (8 * r < 2 ^ L ∨ 7 * 2 ^ L < 8 * r)).card ≤
      2 ^ (L - 3) := by
  have e : (2 : ℕ) ^ L = 8 * 2 ^ (L - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have e4 : (2 : ℕ) ^ (L - 3) = 2 * 2 ^ (L - 4) := by
    rw [← pow_succ']; congr 1; omega
  set N := 2 ^ (L - 4)
  rw [e, e4]
  set F := (Finset.range (8 * (2 * N))).filter fun r => Odd r ∧ (8 * r < 8 * (2 * N) ∨ 7 * (8 * (2 * N)) < 8 * r)
  have hsplit : F ⊆ (F.filter fun r => r < 2 * N) ∪ (F.filter fun r => ¬ r < 2 * N) := by
    intro r hr; by_cases h : r < 2 * N <;> simp [h, hr]; omega
  calc F.card ≤ ((F.filter fun r => r < 2 * N) ∪ (F.filter fun r => ¬ r < 2 * N)).card :=
        Finset.card_le_card hsplit
    _ ≤ (F.filter fun r => r < 2 * N).card + (F.filter fun r => ¬ r < 2 * N).card :=
        Finset.card_union_le _ _
    _ ≤ N + N := by
      apply add_le_add
      · apply card_odd_lt
        intro r hr; simp only [F, Finset.mem_filter, Finset.mem_range] at hr; exact ⟨hr.1.2.1, hr.2⟩
      · have := card_odd_lt N ((F.filter fun r => ¬ r < 2 * N).image fun r => r - 14 * N) (by
          intro s hs
          simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hs
          obtain ⟨r, ⟨⟨hr1, hro, hr2⟩, hr3⟩, rfl⟩ := hs
          rcases hr2 with h | h
          · omega
          · constructor
            · obtain ⟨i, rfl⟩ := hro
              exact ⟨i - 7 * N, by omega⟩
            · omega)
        rwa [Finset.card_image_of_injOn (fun r hr s hs h => by
          simp only [F, Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hr hs
          rcases hr.1.2.2 with h1 | h1 <;> rcases hs.1.2.2 with h2 | h2 <;> omega)] at this
    _ = 2 * N := by ring

/-- **The quarter window**, at level `b`: if `v + 4 ≤ b` and `u` is odd, at most `2^(b-3)` odd `k < 2^b` are
blocked by `2^v u`. -/
theorem blocked_card_le {b v u : ℕ} (hvb : v + 4 ≤ b) (hu : Odd u) :
    ((Finset.range (2 ^ b)).filter fun k => Odd k ∧ ¬ clear8 b (2 ^ v * u) k).card ≤ 2 ^ (b - 3) := by
  set L := b - v with hL
  have hb : 2 ^ b = 2 ^ v * 2 ^ L := pow_split (by omega)
  have hPL : 0 < 2 ^ L := by positivity
  set W := (Finset.range (2 ^ L)).filter fun r => Odd r ∧ (8 * r < 2 ^ L ∨ 7 * 2 ^ L < 8 * r)
  -- k ↦ (u k mod 2^b / 2^L, u k mod 2^L): injective, into range (2^v) × W
  have hinj := Finset.card_le_card_of_injOn (fun k => (u * k % 2 ^ b / 2 ^ L, u * k % 2 ^ L))
    (s := (Finset.range (2 ^ b)).filter fun k => Odd k ∧ ¬ clear8 b (2 ^ v * u) k)
    (t := Finset.range (2 ^ v) ×ˢ W) ?maps ?inj
  · rw [Finset.card_product, Finset.card_range] at hinj
    calc _ ≤ 2 ^ v * W.card := hinj
      _ ≤ 2 ^ v * 2 ^ (L - 3) := Nat.mul_le_mul_left _ (window_card (by omega))
      _ = 2 ^ (b - 3) := by rw [← pow_add]; congr 1; omega
  case maps =>
    intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk
    obtain ⟨hk1, hko, hkc⟩ := hk
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.coe_filter,
      Finset.mem_range, Set.mem_setOf_eq, W]
    have hlt : u * k % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
    refine ⟨?_, Nat.mod_lt _ hPL, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hPL, ← hb]; exact hlt
    · have h2 : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2, ← Nat.odd_iff]; exact hu.mul hko
    · unfold clear8 at hkc
      rw [mul_assoc, mod_split (by omega : v ≤ b)] at hkc
      rw [hb] at hkc
      by_contra hc; push Not at hc
      apply hkc
      have hv : 0 < 2 ^ v := by positivity
      constructor <;> nlinarith [hc.1, hc.2]
  case inj =>
    intro k1 hk1 k2 hk2 h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk1 hk2
    simp only [Prod.mk.injEq] at h
    have hmod : u * k1 % 2 ^ b = u * k2 % 2 ^ b := by
      have e1 := Nat.div_add_mod (u * k1 % 2 ^ b) (2 ^ L)
      have e2 := Nat.div_add_mod (u * k2 % 2 ^ b) (2 ^ L)
      have m1 : u * k1 % 2 ^ b % 2 ^ L = u * k1 % 2 ^ L :=
        Nat.mod_mod_of_dvd _ (by rw [hb]; exact Dvd.intro_left _ rfl)
      have m2 : u * k2 % 2 ^ b % 2 ^ L = u * k2 % 2 ^ L :=
        Nat.mod_mod_of_dvd _ (by rw [hb]; exact Dvd.intro_left _ rfl)
      rw [m1] at e1; rw [m2] at e2
      rw [← e1, ← e2, h.1, h.2]
    have hcop : Nat.Coprime (2 ^ b) u := (Nat.coprime_pow_left_iff (by omega) _ _).mpr
      (Nat.coprime_two_left.mpr hu)
    have := Nat.ModEq.cancel_left_of_coprime (c := u) hcop hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hk1.1, Nat.mod_eq_of_lt hk2.1] at this

/-- At least `2^(b-1)` odd numbers lie below `2^b`. -/
theorem card_odd_range {b : ℕ} (hb : 1 ≤ b) :
    2 ^ (b - 1) ≤ ((Finset.range (2 ^ b)).filter fun k => Odd k).card := by
  have e : (2 : ℕ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have := Finset.card_le_card_of_injOn (fun i => 2 * i + 1) (s := Finset.range (2 ^ (b - 1)))
    (t := (Finset.range (2 ^ b)).filter fun k => Odd k)
    (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨by omega, ⟨i, rfl⟩⟩)
    (fun i _ j _ h => by simp only at h; omega)
  simpa using this

/-- **The union bound.**  Each speed is `2^(v d) u d` with `u d` odd and `v d < b`.  If at most three speeds have
`v d + 4 ≤ b`, some odd `k < 2^b` clears every speed. -/
theorem exists_clear_of_three {b : ℕ} (hb : 1 ≤ b) (S : Finset ℕ) (v u : ℕ → ℕ)
    (hS : ∀ d ∈ S, d = 2 ^ v d * u d ∧ Odd (u d) ∧ v d < b)
    (hdec : (S.filter fun d => v d + 4 ≤ b).card ≤ 3) :
    ∃ k, k < 2 ^ b ∧ Odd k ∧ ∀ d ∈ S, clear8 b d k := by
  set O := (Finset.range (2 ^ b)).filter fun k => Odd k
  set D := S.filter fun d => v d + 4 ≤ b
  set blk : ℕ → Finset ℕ := fun d => (Finset.range (2 ^ b)).filter fun k => Odd k ∧ ¬ clear8 b d k
  set U := D.biUnion blk
  have hU : U.card < O.card := by
    have hO := card_odd_range hb
    rcases D.eq_empty_or_nonempty with hD | ⟨d0, hd0⟩
    · have : U = ∅ := by simp [U, hD]
      rw [this, Finset.card_empty]; exact lt_of_lt_of_le (by positivity) hO
    · have hb4 : 4 ≤ b := by
        have := (Finset.mem_filter.mp hd0).2; omega
      have hsum : U.card ≤ D.card * 2 ^ (b - 3) := by
        calc U.card ≤ ∑ d ∈ D, (blk d).card := Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ D, 2 ^ (b - 3) := by
            apply Finset.sum_le_sum
            intro d hd
            obtain ⟨hdS, hdv⟩ := Finset.mem_filter.mp hd
            obtain ⟨hde, hu, -⟩ := hS d hdS
            simp only [blk]; rw [hde]; exact blocked_card_le hdv hu
          _ = D.card * 2 ^ (b - 3) := by rw [Finset.sum_const, smul_eq_mul]
      have e : (2 : ℕ) ^ (b - 1) = 4 * 2 ^ (b - 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have hp : 0 < 2 ^ (b - 3) := by positivity
      calc U.card ≤ D.card * 2 ^ (b - 3) := hsum
        _ ≤ 3 * 2 ^ (b - 3) := Nat.mul_le_mul_right _ hdec
        _ < 4 * 2 ^ (b - 3) := by omega
        _ = 2 ^ (b - 1) := e.symm
        _ ≤ O.card := hO
  obtain ⟨k, hkO, hkU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  obtain ⟨hk1, hko⟩ := Finset.mem_filter.mp hkO
  rw [Finset.mem_range] at hk1
  refine ⟨k, hk1, hko, fun d hd => ?_⟩
  obtain ⟨hde, hu, hvb⟩ := hS d hd
  by_cases hdv : v d + 4 ≤ b
  · by_contra hc
    apply hkU
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hdv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hko, hc⟩⟩
  · rw [hde]; exact clear8_auto hvb (by omega) hu hko

/-- A clear dyadic instant is lonely at `1/8`. -/
theorem lonely_of_clear8 {b d k : ℕ} (h : clear8 b d k) :
    (8 : ℝ)⁻¹ ≤ circDist ((d : ℝ) * ((k : ℝ) / 2 ^ b)) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨q, r, hq, hr⟩ : ∃ q r : ℕ, q = d * k / 2 ^ b ∧ r = d * k % 2 ^ b := ⟨_, _, rfl, rfl⟩
  rw [← hr] at h1 h2
  have hdk : (d : ℝ) * k = (2 : ℝ) ^ b * q + r := by
    have := Nat.div_add_mod (d * k) (2 ^ b)
    rw [← hq, ← hr] at this
    exact_mod_cast this.symm
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsplit : (d : ℝ) * ((k : ℝ) / 2 ^ b) = ((q : ℤ) : ℝ) + (r : ℝ) / 2 ^ b := by
    rw [mul_div_assoc', hdk]; push_cast; field_simp
  rw [hsplit, add_comm, ConstructionN.circDist_add_int]
  have r1 : ((2 ^ b : ℕ) : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast h1
  have r2 : 8 * (r : ℝ) ≤ ((7 * 2 ^ b : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at r1 r2
  apply circDist_ge_of_window (m := 0) _ _ (by norm_num)
  · push_cast; rw [le_div_iff₀ hNpos]; nlinarith
  · push_cast; rw [div_le_iff₀ hNpos]; nlinarith

/-- **Order eight, union bound on dyadic instants.**  A set of positive integers, a level `b` above every
2-adic valuation, and at most three speeds whose valuation is at least four below `b`: the instant `k / 2^b`
(some odd `k`) is lonely at `1/8`. -/
theorem lonely_of_three (S : Finset ℕ) (hpos : ∀ d ∈ S, 0 < d) {b : ℕ} (hb : 1 ≤ b)
    (htop : ∀ d ∈ S, d.factorization 2 < b)
    (hdec : (S.filter fun d => d.factorization 2 + 4 ≤ b).card ≤ 3) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ S, (8 : ℝ)⁻¹ ≤ circDist ((d : ℝ) * t) := by
  have hdec' : ∀ d ∈ S, d = 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) ∧
      Odd (d / 2 ^ d.factorization 2) ∧ d.factorization 2 < b := by
    intro d hd
    refine ⟨(Nat.ordProj_mul_ordCompl_eq_self d 2).symm, ?_, htop d hd⟩
    have hnd := Nat.not_dvd_ordCompl Nat.prime_two (hpos d hd).ne'
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨k, -, hko, hk⟩ := exists_clear_of_three hb S (fun d => d.factorization 2)
    (fun d => d / 2 ^ d.factorization 2) hdec' hdec
  exact ⟨(k : ℝ) / 2 ^ b, by have := hko.pos; positivity, fun d hd => lonely_of_clear8 (hk d hd)⟩

end LRC.DyadicUnion
