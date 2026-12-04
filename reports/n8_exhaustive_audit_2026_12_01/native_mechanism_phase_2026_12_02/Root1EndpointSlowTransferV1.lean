import Fresh.Localisation

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 20, 22.

Report-only proof draft for the exact root-1 guarded family. The finite
reference-endpoint membership theorem is the next section to add; this file
already records the exact slow-reader transfer under each endpoint label.
Root owns compilation. No new cascade/data run is involved.
-/

namespace N8Review.Root1EndpointSlowTransfer

open Fresh Fresh.Localisation

def Root1Domain (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧
  2 ≤ g 2 ∧ g 2 ≤ 3 ∧
  4 ≤ g 3 ∧ g 3 ≤ 5 ∧
  5 ≤ g 4 ∧ g 4 ≤ 6 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧
  25 ≤ g 6 ∧ g 6 ≤ 26 ∧
  g 1 ≤ g 2 ∧ g 2 ≤ g 3

def FastEndpoint (g : Fin 7 → ℝ) (R : ℝ) : Prop :=
  R = 1 ∨ R = 9/g 5 ∨ R = 33/g 6 ∨ R = 9/g 4 ∨ R = 41/g 6

theorem clear_of_product_window {d R : ℝ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hprod : d*R ≤ 7) :
    (1/8 : ℝ) ≤ distInt (d*(R/8)) := by
  have hprodlo : 1 ≤ d*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hR)]
  have he : d*(R/8) = (d*R)/8 := by ring
  rw [he]
  apply clear_of_window (0 : ℤ)
  · norm_num
    exact div_le_div_of_nonneg_right hprodlo (by norm_num)
  · norm_num
    exact div_le_div_of_nonneg_right hprod (by norm_num)

theorem slow_coordinate_bounds {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (i : Fin 7) (hi : i.val ≤ 3) : 1 ≤ g i ∧ g i ≤ g 3 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  fin_cases i
  · rw [h0]; constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · norm_num at hi

theorem endpoint_bounds {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) {R : ℝ}
    (hR : FastEndpoint g R) : 1 ≤ R ∧ R ≤ 7/4 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hR with hR | hR | hR | hR | hR
  · rw [hR]; norm_num
  · rw [hR]
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 5)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 5)]; nlinarith
  · rw [hR]
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
  · rw [hR]
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 4)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 4)]; nlinarith [hA]
  · rw [hR]
    constructor
    · rw [le_div_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith
    · rw [div_le_iff₀ (by linarith : (0:ℝ)<g 6)]; nlinarith

theorem slow_clear_at_fast_endpoint {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hA : 9*g 3 ≤ 7*g 4) (hG : 41*g 3 ≤ 7*g 6) {R : ℝ}
    (hRtag : FastEndpoint g R) (i : Fin 7) (hi : i.val ≤ 3) :
    (1/8 : ℝ) ≤ distInt (g i*(R/8)) := by
  obtain ⟨hRlo,hRhi⟩ := endpoint_bounds hp hA hG hRtag
  obtain ⟨hdlo,hdhi⟩ := slow_coordinate_bounds hp i hi
  rcases hRtag with hR | hR | hR | hR | hR
  · rw [hR]
    exact clear_of_product_window hdlo (by norm_num) (by
      have h := mul_le_mul_of_nonneg_right hdhi (by norm_num : (0:ℝ) ≤ (1:ℝ))
      norm_num at h ⊢
      linarith)
  · rw [hR]
    apply clear_of_product_window hdlo hRlo
    have h := mul_le_mul_of_nonneg_right hdhi (by linarith : (0:ℝ) ≤ (9/g 5))
    rw [mul_div_assoc] at h
    have hp5 : 0 < g 5 := by linarith [hp.2.2.2.2.2.2.2.2.2.1]
    rw [mul_div_assoc]
    apply (div_le_iff₀ hp5).2
    nlinarith
  · rw [hR]
    apply clear_of_product_window hdlo hRlo
    have hp6 : 0 < g 6 := by linarith [hp.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [div_le_iff₀ hp6]
    have h := mul_le_mul_of_nonneg_right hdhi (by positivity : (0:ℝ) ≤ (33/g 6))
    nlinarith [hG]
  · rw [hR]
    apply clear_of_product_window hdlo hRlo
    have hp4 : 0 < g 4 := by linarith [hp.2.2.2.2.2.2.2.1]
    rw [div_le_iff₀ hp4]
    have h := mul_le_mul_of_nonneg_right hdhi (by positivity : (0:ℝ) ≤ (9/g 4))
    nlinarith [hA]
  · rw [hR]
    apply clear_of_product_window hdlo hRlo
    have hp6 : 0 < g 6 := by linarith [hp.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [div_le_iff₀ hp6]
    have h := mul_le_mul_of_nonneg_right hdhi (by positivity : (0:ℝ) ≤ (41/g 6))
    nlinarith [hG]

#print axioms clear_of_product_window
#print axioms endpoint_bounds
#print axioms slow_clear_at_fast_endpoint

end N8Review.Root1EndpointSlowTransfer
