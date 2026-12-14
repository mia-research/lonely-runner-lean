import LonelyRunner.LRC.Spec.GridBox84_0
import LonelyRunner.LRC.Spec.GridBox84_1
import LonelyRunner.LRC.Spec.GridBox84_2
import LonelyRunner.LRC.Spec.GridBox84_3
import LonelyRunner.LRC.Spec.GridBox84_4
import LonelyRunner.LRC.Spec.GridBox84_5
import LonelyRunner.LRC.Spec.GridBox84_6
import LonelyRunner.LRC.Spec.GridBox84_7
import LonelyRunner.LRC.Spec.GridBox84_8
import LonelyRunner.LRC.Spec.GridBox84_9
import LonelyRunner.LRC.Spec.GridBox84_10
import LonelyRunner.LRC.Spec.GridBox84_11
import LonelyRunner.LRC.Spec.GridBox84_12

/-!
# The order-eight four-coordinate GRID box, every subject (E1101)

Speeds `(1, 2, 3, 4, 5 + d₀, 6 + d₁, 7 + d₂, 8 + d₃)`, `0 ≤ dᵢ ≤ 1`, adjacent displaced gaps positive.
Binary trees over the exact cover `box4_cover_v2`; leaves in `GridBox84_*`: an explicit time, the near-pair
bridge `near_pair4` with a `kPhase_*` case, or a cut along an affine plane with one of these on each side.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.GridBox84

open LRC.SpecN LRC.SpecN.GridBox

theorem subject0 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 0 := by
  rcases le_total d₀ ((1 : ℝ) / 2) with s1 | s1
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · exact s0_l0 d₀ d₁ d₂ d₃ h0l s5 h1l s4 h2l s3 h3l s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · exact s0_l1 d₀ d₁ d₂ d₃ s5 s1 h1l s4 h2l s3 h3l s6
            · exact s0_l2 d₀ d₁ d₂ d₃ s5 s1 h1l s4 h2l s3 s6 s2
        · exact s0_l3 d₀ d₁ d₂ d₃ h0l s1 s4 h1u h2l s3 h3l s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · exact s0_l4 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u h3l s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l5 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 s7 h3l s6
              · exact s0_l6 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s7 h2u h3l s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l7 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 s7 s6 s2
              · exact s0_l8 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s7 h2u s6 s2
        · exact s0_l9 d₀ d₁ d₂ d₃ h0l s1 s4 h1u s3 h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · exact s0_l10 d₀ d₁ d₂ d₃ h0l s1 h1l h1u h2l s3 s2 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s0_l11 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l12 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 s7 s6 h3u
              · exact s0_l13 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s7 h2u s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s0_l14 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s2 s6
            · exact s0_l15 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s6 h3u
        · exact s0_l16 d₀ d₁ d₂ d₃ h0l s1 s4 h1u s3 h2u s2 h3u
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · exact s0_l17 d₀ d₁ d₂ d₃ s1 h0u h1l h1u h2l h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · exact s0_l18 d₀ d₁ d₂ d₃ s1 h0u h1l h1u h2l s3 s2 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l19 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 s2 s6
              · exact s0_l20 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s7 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l21 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s0_l22 d₀ d₁ d₂ d₃ s1 s5 h1l s8 s7 h2u s6 h3u
                · exact s0_l23 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s0_l24 d₀ d₁ d₂ d₃ s5 h0u h1l s4 s3 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s0_l25 d₀ d₁ d₂ d₃ s5 h0u h1l s4 s3 s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s0_l26 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s7 h2u s6 h3u
                · exact s0_l27 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u s6 h3u
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s0_l28 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u s2 s6
            · exact s0_l29 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u s6 h3u
          · exact s0_l30 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 h2u s2 h3u

theorem subject1 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 1 := by
  exact s1_l31 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u

theorem subject2 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 2 := by
  exact s2_l32 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u

theorem subject3 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 3 := by
  exact s3_l33 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u

theorem subject4 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 4 := by
  rcases le_total d₀ ((1 : ℝ) / 2) with s1 | s1
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · exact s4_l34 d₀ d₁ d₂ d₃ h0l s1 h1l h1u h2l h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · exact s4_l35 d₀ d₁ d₂ d₃ h0l s5 h1l s4 h2l s3 s2 h3u
          · exact s4_l36 d₀ d₁ d₂ d₃ s5 s1 h1l s4 h2l s3 s2 h3u
        · exact s4_l37 d₀ d₁ d₂ d₃ h0l s1 s4 h1u h2l s3 s2 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · exact s4_l38 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s2 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s4_l39 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s2 s6
            · exact s4_l40 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s6 h3u
        · exact s4_l41 d₀ d₁ d₂ d₃ h0l s1 s4 h1u s3 h2u s2 h3u
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s4_l42 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l43 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 s3 h3l s6
                  · exact s4_l44 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 s3 h3l s6
                · exact s4_l45 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s4_l46 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s7 s6 s2
              · exact s4_l47 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s7 s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l48 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s7 h3l s6
                  · exact s4_l49 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s7 h3l s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l50 d₀ d₁ d₂ d₃ s5 s9 s8 s4 h2l s7 h3l s6
                  · exact s4_l51 d₀ d₁ d₂ d₃ s9 h0u s8 s4 h2l s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l52 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 h3l s6
                  · exact s4_l53 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 h3l s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l54 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 s3 h3l s6
                  · exact s4_l55 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l56 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s7 s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s4_l57 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s11 s6 s10 hγ₀
                      · exact s4_l58 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s7 s6 s10 hγ₀
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s4_l59 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s11 s10 s2 hγ₀
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l60 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s11 s7 s10 s2 hγ₀
                        · exact s4_l61 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s11 s7 s10 s2
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l62 d₀ d₁ d₂ d₃ s5 s9 s8 s4 h2l s7 s6 s2
                  · exact s4_l63 d₀ d₁ d₂ d₃ s9 h0u s8 s4 h2l s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l64 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s4_l65 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 s6 s10 hγ₀
                    · exact s4_l66 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 s10 s2 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l67 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 s3 s6 s2
                  · exact s4_l68 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 s3 s6 s2
        · exact s4_l69 d₀ d₁ d₂ d₃ s1 h0u s4 h1u h2l s3 h3l s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s4_l70 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s7 h3l s10
                    · exact s4_l71 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s7 s10 s6
                  · exact s4_l72 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 h3l s6
                · exact s4_l73 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l74 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u h3l s6
                  · exact s4_l75 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u h3l s6
                · exact s4_l76 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u h3l s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l77 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s3 s11 s6 s10
                          · exact s4_l78 d₀ d₁ d₂ d₃ s13 s9 h1l s12 s3 s11 s6 s10
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l79 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s3 s11 s6 s10
                          · exact s4_l80 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s3 s11 s6 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l81 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s11 s7 s6 s10
                          · exact s4_l82 d₀ d₁ d₂ d₃ s13 s9 h1l s12 s11 s7 s6 s10
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · rcases le_total d₃ ((5 : ℝ) / 16) with s14 | s14
                            · exact s4_l83 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s11 s7 s6 s14
                            · rcases le_total d₂ ((11 : ℝ) / 16) with s15 | s15
                              · exact s4_l84 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s11 s15 s14 s10
                              · exact s4_l85 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s15 s7 s14 s10
                          · exact s4_l86 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s11 s7 s6 s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · rcases le_total d₃ ((7 : ℝ) / 16) with s14 | s14
                            · exact s4_l87 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s3 s11 s10 s14
                            · exact s4_l88 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s3 s11 s14 s2
                          · exact s4_l89 d₀ d₁ d₂ d₃ s13 s9 h1l s12 s3 s11 s10 s2
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l90 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s3 s11 s10 s2
                          · exact s4_l91 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s3 s11 s10 s2
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · rcases le_total d₃ ((7 : ℝ) / 16) with s14 | s14
                            · exact s4_l92 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s11 s7 s10 s14
                            · exact s4_l93 d₀ d₁ d₂ d₃ s1 s13 h1l s12 s11 s7 s14 s2
                          · exact s4_l94 d₀ d₁ d₂ d₃ s13 s9 h1l s12 s11 s7 s10 s2
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l95 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s11 s7 s10 s2
                          · exact s4_l96 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s11 s7 s10 s2
                  · exact s4_l97 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 s6 s2
                · exact s4_l98 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s3 s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l99 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u s6 s2
                  · exact s4_l100 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u s6 s2
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l101 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s7 h2u s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s4_l102 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s7 h2u s6 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l103 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s7 s11 s10 s2
                          · exact s4_l104 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s7 s11 s10 s2
                        · exact s4_l105 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s7 s11 s10 s2
                      · exact s4_l106 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s11 h2u s10 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s4_l107 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s3 s11 h3l s10 hγ₀
                      · exact s4_l108 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 s7 h3l s10 hγ₀
                    · exact s4_l109 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s3 s7 s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l110 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s3 s11 h3l s10 hγ₀
                        · exact s4_l111 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s3 s11 h3l s10
                      · exact s4_l112 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s7 h3l s10 hγ₀
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l113 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s3 s11 s10 s6 hγ₀
                        · exact s4_l114 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s3 s11 s10 s6
                      · exact s4_l115 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s7 s10 s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l116 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s3 s7 h3l s6
                  · exact s4_l117 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l118 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 h2u h3l s6 hγ₀
                  · exact s4_l119 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u h3l s6 hγ₀
                · exact s4_l120 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u h3l s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l121 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s3 s7 s6 s2
                  · exact s4_l122 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s3 s7 s6 s2 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l123 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s3 s7 s6 s2
                  · exact s4_l124 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s3 s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l125 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 h2u s6 s2 hγ₀
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s4_l126 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s6 s10 hγ₀
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l127 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s7 s11 s10 s2 hγ₀
                        · exact s4_l128 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s7 s11 s10 s2
                      · exact s4_l129 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 h2u s10 s2 hγ₀
                · exact s4_l130 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u s6 s2
        · exact s4_l131 d₀ d₁ d₂ d₃ s1 h0u s4 h1u s3 h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s4_l132 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s4_l133 d₀ d₁ d₂ d₃ s1 s5 h1l s8 s7 s3 s2 s6
                · exact s4_l134 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s4_l135 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l136 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 s3 s6 h3u
                  · exact s4_l137 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 s3 s6 h3u
                · exact s4_l138 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 s3 s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l139 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s7 s2 s6
                  · exact s4_l140 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s7 s2 s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l141 d₀ d₁ d₂ d₃ s5 s9 s8 s4 h2l s7 s2 s6
                  · exact s4_l142 d₀ d₁ d₂ d₃ s9 h0u s8 s4 h2l s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l143 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s2 s6 hγ₀
                  · exact s4_l144 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 s2 s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l145 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 s3 s2 s6
                  · exact s4_l146 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l147 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s7 s6 h3u
                  · exact s4_l148 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s7 s6 h3u hγ₀
                · exact s4_l149 d₀ d₁ d₂ d₃ s5 h0u s8 s4 h2l s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l150 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s6 h3u hγ₀
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s4_l151 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s11 s6 s10 hγ₀
                      · exact s4_l152 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s3 s6 s10 hγ₀
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s4_l153 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s11 s10 h3u hγ₀
                      · exact s4_l154 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s3 s10 h3u hγ₀
                · exact s4_l155 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 s3 s6 h3u
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · exact s4_l156 d₀ d₁ d₂ d₃ s1 s5 s4 h1u h2l s3 s2 h3u
          · exact s4_l157 d₀ d₁ d₂ d₃ s5 h0u s4 h1u h2l s3 s2 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s4_l158 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s11 s2 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l159 d₀ d₁ d₂ d₃ s1 s9 h1l s12 s11 s7 s2 s10
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l160 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s11 s7 s2 s10
                          · exact s4_l161 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s11 s7 s2 s10
                    · exact s4_l162 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s7 s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s4_l163 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s11 s2 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l164 d₀ d₁ d₂ d₃ s9 s5 h1l s12 s11 s7 s2 s10
                        · exact s4_l165 d₀ d₁ d₂ d₃ s9 s5 s12 s8 s11 s7 s2 s10
                    · exact s4_l166 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 s10 s6
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s4_l167 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s3 s11 s2 s10
                      · exact s4_l168 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s11 s7 s2 s10
                    · exact s4_l169 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s3 s7 s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s4_l170 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s3 s11 s2 s10
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · rcases le_total d₃ ((9 : ℝ) / 16) with s14 | s14
                            · exact s4_l171 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s11 s7 s2 s14
                            · exact s4_l172 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s11 s7 s14 s10
                          · exact s4_l173 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s11 s7 s2 s10
                        · exact s4_l174 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s11 s7 s2 s10
                    · exact s4_l175 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s3 s7 s10 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l176 d₀ d₁ d₂ d₃ s1 s9 h1l s12 s7 s11 s2 s10
                        · rcases le_total d₀ ((9 : ℝ) / 16) with s13 | s13
                          · exact s4_l177 d₀ d₁ d₂ d₃ s1 s13 s12 s8 s7 s11 s2 s10
                          · rcases le_total d₃ ((9 : ℝ) / 16) with s14 | s14
                            · rcases le_total d₂ ((13 : ℝ) / 16) with s15 | s15
                              · exact s4_l178 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s7 s15 s2 s14
                              · exact s4_l179 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s15 s11 s2 s14
                            · exact s4_l180 d₀ d₁ d₂ d₃ s13 s9 s12 s8 s7 s11 s14 s10
                      · exact s4_l181 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s11 h2u s2 s10
                    · exact s4_l182 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l183 d₀ d₁ d₂ d₃ s9 s5 h1l s12 s7 s11 s2 s10
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l184 d₀ d₁ d₂ d₃ s9 s13 s12 s8 s7 s11 s2 s10
                          · exact s4_l185 d₀ d₁ d₂ d₃ s13 s5 s12 s8 s7 s11 s2 s10
                      · exact s4_l186 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s11 h2u s2 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l187 d₀ d₁ d₂ d₃ s9 s5 h1l s12 s7 s11 s10 s6
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · rcases le_total d₃ ((11 : ℝ) / 16) with s14 | s14
                            · exact s4_l188 d₀ d₁ d₂ d₃ s9 s13 s12 s8 s7 s11 s10 s14
                            · exact s4_l189 d₀ d₁ d₂ d₃ s9 s13 s12 s8 s7 s11 s14 s6
                          · exact s4_l190 d₀ d₁ d₂ d₃ s13 s5 s12 s8 s7 s11 s10 s6
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s4_l191 d₀ d₁ d₂ d₃ s9 s5 h1l s12 s11 h2u s10 s6
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l192 d₀ d₁ d₂ d₃ s9 s13 s12 s8 s11 h2u s10 s6
                          · exact s4_l193 d₀ d₁ d₂ d₃ s13 s5 s12 s8 s11 h2u s10 s6
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s4_l194 d₀ d₁ d₂ d₃ s1 s9 s8 s12 s7 s11 s2 s10
                        · exact s4_l195 d₀ d₁ d₂ d₃ s1 s9 s12 s4 s7 s11 s2 s10
                      · exact s4_l196 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s11 h2u s2 s10
                    · exact s4_l197 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s7 h2u s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l198 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s7 s11 s2 s10
                          · exact s4_l199 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s7 s11 s2 s10
                        · exact s4_l200 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s7 s11 s2 s10
                      · exact s4_l201 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s11 h2u s2 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l202 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s7 s11 s10 s6
                          · exact s4_l203 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s7 s11 s10 s6
                        · exact s4_l204 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s7 s11 s10 s6
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s4_l205 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 h2u s10 s6
                        · exact s4_l206 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s11 h2u s10 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s4_l207 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l208 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u s6 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l209 d₀ d₁ d₂ d₃ s9 s13 h1l s12 s7 s11 s6 s10
                          · rcases le_total d₃ ((13 : ℝ) / 16) with s14 | s14
                            · exact s4_l210 d₀ d₁ d₂ d₃ s13 s5 h1l s12 s7 s11 s6 s14
                            · exact s4_l211 d₀ d₁ d₂ d₃ s13 s5 h1l s12 s7 s11 s14 s10
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l212 d₀ d₁ d₂ d₃ s9 s13 s12 s8 s7 s11 s6 s10
                          · rcases le_total d₃ ((13 : ℝ) / 16) with s14 | s14
                            · exact s4_l213 d₀ d₁ d₂ d₃ s13 s5 s12 s8 s7 s11 s6 s14
                            · exact s4_l214 d₀ d₁ d₂ d₃ s13 s5 s12 s8 s7 s11 s14 s10
                      · exact s4_l215 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s11 h2u s6 s10
                    · exact s4_l216 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u s10 h3u
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s4_l217 d₀ d₁ d₂ d₃ s1 s9 s8 s4 s7 h2u s6 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · rcases le_total d₀ ((11 : ℝ) / 16) with s13 | s13
                          · exact s4_l218 d₀ d₁ d₂ d₃ s9 s13 s8 s12 s7 s11 s6 s10
                          · rcases le_total d₃ ((13 : ℝ) / 16) with s14 | s14
                            · exact s4_l219 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s7 s11 s6 s14
                            · exact s4_l220 d₀ d₁ d₂ d₃ s13 s5 s8 s12 s7 s11 s14 s10
                        · exact s4_l221 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s7 s11 s6 s10
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s4_l222 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 h2u s6 s10
                        · exact s4_l223 d₀ d₁ d₂ d₃ s9 s5 s12 s4 s11 h2u s6 s10
                    · exact s4_l224 d₀ d₁ d₂ d₃ s9 s5 s8 s4 s7 h2u s10 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l225 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s3 s7 s2 s6 hγ₀
                  · exact s4_l226 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s3 s7 s2 s6 hγ₀
                · exact s4_l227 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s3 s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l228 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 h2u s2 s6
                  · exact s4_l229 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s2 s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l230 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u s2 s6
                  · exact s4_l231 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s4_l232 d₀ d₁ d₂ d₃ s5 h0u h1l s4 s3 s7 s6 h3u hγ₀
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s4_l233 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 h2u s6 h3u
                  · exact s4_l234 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s6 h3u hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · exact s4_l235 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u s6 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s4_l236 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 s11 s10 h3u
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s4_l237 d₀ d₁ d₂ d₃ s5 s9 s8 s12 s11 h2u s10 h3u
                        · exact s4_l238 d₀ d₁ d₂ d₃ s5 s9 s12 s4 s11 h2u s10 h3u
                  · exact s4_l239 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 h2u s6 h3u
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · exact s4_l240 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u s2 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s4_l241 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 h2u s2 s6
            · exact s4_l242 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 h2u s6 h3u

theorem subject5 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 5 := by
  rcases le_total d₀ ((1 : ℝ) / 2) with s1 | s1
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s5_l243 d₀ d₁ d₂ d₃ h0l s1 h1l s4 h2l s3 h3l s2
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l244 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 h3l s6
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l245 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s11 h3l s10 hγ₁
                      · exact s5_l246 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 h3l s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l247 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s5_l248 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l249 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 h3l s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l250 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 s7 h3l s10
                        · exact s5_l251 d₀ d₁ d₂ d₃ s9 s5 s12 h1u s11 s7 h3l s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l252 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 s6 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l253 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 s7 s10 s6
                        · exact s5_l254 d₀ d₁ d₂ d₃ s9 s5 s12 h1u s11 s7 s10 s6
              · exact s5_l255 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l256 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 s6 s2
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l257 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l258 d₀ d₁ d₂ d₃ h0l s9 s8 s12 s11 s7 s6 s10
                        · exact s5_l259 d₀ d₁ d₂ d₃ h0l s9 s12 h1u s11 s7 s6 s10
                    · exact s5_l260 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s7 s10 s2 hγ₁
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l261 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s6 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l262 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 s7 s6 s10
                        · exact s5_l263 d₀ d₁ d₂ d₃ s9 s5 s12 h1u s11 s7 s6 s10 hγ₁
                    · exact s5_l264 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s10 s2 hγ₁
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l265 d₀ d₁ d₂ d₃ h0l s5 s4 s8 s7 s3 s6 s2
                · exact s5_l266 d₀ d₁ d₂ d₃ h0l s5 s8 h1u s7 s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l267 d₀ d₁ d₂ d₃ s5 s1 s4 s8 h2l s7 h3l s6
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l268 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 h3l s10 hγ₁
                      · exact s5_l269 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 h3l s10
                    · exact s5_l270 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s10 s6 hγ₁
                  · exact s5_l271 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 h3l s6 hγ₁
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l272 d₀ d₁ d₂ d₃ s5 s1 s4 s8 s7 s3 h3l s6
                · exact s5_l273 d₀ d₁ d₂ d₃ s5 s1 s8 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · exact s5_l274 d₀ d₁ d₂ d₃ s5 s9 s4 s8 h2l s7 s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l275 d₀ d₁ d₂ d₃ s9 s1 s4 s8 h2l s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l276 d₀ d₁ d₂ d₃ s9 s1 s4 s8 h2l s11 s10 s2
                      · exact s5_l277 d₀ d₁ d₂ d₃ s9 s1 s4 s8 s11 s7 s10 s2
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l278 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s6 s10 hγ₁
                    · exact s5_l279 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s10 s2 hγ₁
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l280 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 s6 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l281 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s5_l282 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s10 s2
              · exact s5_l283 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 s6 s2
      · exact s5_l284 d₀ d₁ d₂ d₃ h0l s1 h1l h1u s3 h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s5_l285 d₀ d₁ d₂ d₃ h0l s1 h1l s4 h2l s3 s2 h3u
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l286 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 s2 s6
                · exact s5_l287 d₀ d₁ d₂ d₃ h0l s5 s8 h1u h2l s7 s2 s6 hγ₁
              · exact s5_l288 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l289 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l290 d₀ d₁ d₂ d₃ h0l s9 s8 s12 h2l s11 s6 s10
                        · exact s5_l291 d₀ d₁ d₂ d₃ h0l s9 s12 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l292 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l293 d₀ d₁ d₂ d₃ h0l s9 s8 s12 h2l s11 s10 h3u
                        · exact s5_l294 d₀ d₁ d₂ d₃ h0l s9 s12 h1u h2l s11 s10 h3u hγ₁
                      · exact s5_l295 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 s10 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l296 d₀ d₁ d₂ d₃ s9 s5 s8 s12 h2l s11 s6 s10
                        · exact s5_l297 d₀ d₁ d₂ d₃ s9 s5 s12 h1u h2l s11 s6 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l298 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 s7 s6 s10
                        · exact s5_l299 d₀ d₁ d₂ d₃ s9 s5 s12 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l300 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 h3u hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l301 d₀ d₁ d₂ d₃ s9 s5 s8 s12 s11 s7 s10 h3u
                        · exact s5_l302 d₀ d₁ d₂ d₃ s9 s5 s12 h1u s11 s7 s10 h3u
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l303 d₀ d₁ d₂ d₃ h0l s5 s4 s8 s7 s3 s6 h3u
                · exact s5_l304 d₀ d₁ d₂ d₃ h0l s5 s8 h1u s7 s3 s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l305 d₀ d₁ d₂ d₃ s5 s9 s4 s8 h2l s11 s2 s10
                      · exact s5_l306 d₀ d₁ d₂ d₃ s5 s9 s4 s8 s11 s7 s2 s10
                    · exact s5_l307 d₀ d₁ d₂ d₃ s5 s9 s4 s8 h2l s7 s10 s6
                  · exact s5_l308 d₀ d₁ d₂ d₃ s9 s1 s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · exact s5_l309 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s2 s6 hγ₁
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l310 d₀ d₁ d₂ d₃ s9 s1 s8 s12 h2l s11 s2 s10
                        · exact s5_l311 d₀ d₁ d₂ d₃ s9 s1 s12 h1u h2l s11 s2 s10 hγ₁
                      · exact s5_l312 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s2 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l313 d₀ d₁ d₂ d₃ s9 s1 s8 s12 h2l s11 s10 s6
                        · exact s5_l314 d₀ d₁ d₂ d₃ s9 s1 s12 h1u h2l s11 s10 s6 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l315 d₀ d₁ d₂ d₃ s9 s1 s8 s12 s11 s7 s10 s6
                        · exact s5_l316 d₀ d₁ d₂ d₃ s9 s1 s12 h1u s11 s7 s10 s6 hγ₁
              · exact s5_l317 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l318 d₀ d₁ d₂ d₃ s5 s1 s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l319 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l320 d₀ d₁ d₂ d₃ s5 s9 s8 s12 s11 s7 s6 s10
                        · exact s5_l321 d₀ d₁ d₂ d₃ s5 s9 s12 h1u s11 s7 s6 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l322 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 h3u hγ₁
                      · exact s5_l323 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l324 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l325 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s6 s10
                    · exact s5_l326 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 s10 h3u hγ₁
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l327 d₀ d₁ d₂ d₃ s5 s1 s4 s8 s7 s3 s6 h3u
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · exact s5_l328 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s7 s3 s6 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · exact s5_l329 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s7 s3 s6 s10
                    · exact s5_l330 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s7 s3 s10 h3u
      · exact s5_l331 d₀ d₁ d₂ d₃ h0l s1 h1l h1u s3 h2u s2 h3u
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l332 d₀ d₁ d₂ d₃ s1 s5 h1l s8 h2l s7 h3l s6
                · exact s5_l333 d₀ d₁ d₂ d₃ s1 s5 s8 s4 h2l s7 h3l s6
              · exact s5_l334 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s7 s3 h3l s6
            · exact s5_l335 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l336 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s11 h3l s10 hγ₀
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l337 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 h3l s10
                        · exact s5_l338 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 h3l s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l339 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s11 s10 s6 hγ₀
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l340 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s10 s6
                        · exact s5_l341 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s10 s6
                  · exact s5_l342 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s7 h3l s6 hγ₀
                · exact s5_l343 d₀ d₁ d₂ d₃ s5 h0u s8 s4 h2l s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l344 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 h3l s10
                        · exact s5_l345 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 h3l s10
                      · exact s5_l346 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 s3 h3l s10
                    · exact s5_l347 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s10 s6
                  · exact s5_l348 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 h3l s6 hγ₀
                · exact s5_l349 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l350 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s11 s6 s10 hγ₀
                      · exact s5_l351 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 s7 s6 s10
                    · exact s5_l352 d₀ d₁ d₂ d₃ s5 s9 h1l s8 h2l s7 s10 s2 hγ₀
                  · exact s5_l353 d₀ d₁ d₂ d₃ s9 h0u h1l s8 h2l s7 s6 s2 hγ₀
                · exact s5_l354 d₀ d₁ d₂ d₃ s5 h0u s8 s4 h2l s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l355 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s6 s10
                    · exact s5_l356 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s3 s10 s2 hγ₀
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s5_l357 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s11 s6 s10 hγ₀
                      · exact s5_l358 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s3 s6 s10 hγ₀
                    · exact s5_l359 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s3 s10 s2 hγ₀
                · exact s5_l360 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 s3 s6 s2
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l361 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 h3l s6
                · exact s5_l362 d₀ d₁ d₂ d₃ s1 s5 s8 h1u h2l s7 h3l s6 hγ₁
              · exact s5_l363 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l364 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 s6 s2
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l365 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s7 s6 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l366 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s5_l367 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s11 s7 s10 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l368 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s6 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l369 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s5_l370 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s10 s2
              · exact s5_l371 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l372 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 h3l s6
                · exact s5_l373 d₀ d₁ d₂ d₃ s5 h0u s8 h1u h2l s7 h3l s6 hγ₁
              · exact s5_l374 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l375 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 s6 s2
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l376 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l377 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l378 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s5_l379 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l380 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l381 d₀ d₁ d₂ d₃ s9 h0u s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l382 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s5_l383 d₀ d₁ d₂ d₃ s9 h0u s8 h1u s11 s7 s10 s2
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l384 d₀ d₁ d₂ d₃ s5 h0u s4 s8 s7 s3 s6 s2
                · exact s5_l385 d₀ d₁ d₂ d₃ s5 h0u s8 h1u s7 s3 s6 s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · exact s5_l386 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 h2u h3l s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s5_l387 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s7 s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l388 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 s6 s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · exact s5_l389 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s11 s10 s2
                      · exact s5_l390 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s11 s7 s10 s2
                · exact s5_l391 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s3 s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l392 d₀ d₁ d₂ d₃ s1 s5 h1l s8 s7 h2u s6 s2
                · exact s5_l393 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l394 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 h3l s10
                        · exact s5_l395 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 h3l s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l396 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 h3l s10 hγ₀
                        · exact s5_l397 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 h3l s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l398 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s10 s6
                        · exact s5_l399 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s10 s6
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l400 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s10 s6 hγ₀
                        · exact s5_l401 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l402 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s3 s11 h3l s10 hγ₀
                        · exact s5_l403 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s3 s11 h3l s10
                      · exact s5_l404 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s7 h3l s10 hγ₀
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l405 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s3 s11 s10 s6 hγ₀
                        · exact s5_l406 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s3 s11 s10 s6
                      · exact s5_l407 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s11 s7 s10 s6 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s5_l408 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s3 s7 h3l s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s5_l409 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s3 s11 h3l s10
                        · exact s5_l410 d₀ d₁ d₂ d₃ s9 h0u s12 s4 s3 s11 h3l s10
                      · exact s5_l411 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s11 s7 h3l s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s5_l412 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s3 s11 s10 s6
                        · exact s5_l413 d₀ d₁ d₂ d₃ s9 h0u s12 s4 s3 s11 s10 s6
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s5_l414 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s11 s7 s10 s6
                        · exact s5_l415 d₀ d₁ d₂ d₃ s9 h0u s12 s4 s11 s7 s10 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l416 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s7 h2u h3l s6 hγ₀
                · exact s5_l417 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u h3l s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l418 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s3 s7 s6 s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l419 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s10 s2
                        · exact s5_l420 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s10 s2
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l421 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s10 s2
                        · exact s5_l422 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s10 s2
                  · exact s5_l423 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s3 s7 s6 s2 hγ₀
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s5_l424 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s3 s7 s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s5_l425 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s3 s11 s6 s10
                        · exact s5_l426 d₀ d₁ d₂ d₃ s9 h0u s12 s4 s3 s11 s6 s10
                      · rcases le_total d₁ ((3 : ℝ) / 8) with s12 | s12
                        · exact s5_l427 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s11 s7 s6 s10
                        · exact s5_l428 d₀ d₁ d₂ d₃ s9 h0u s12 s4 s11 s7 s6 s10
                    · exact s5_l429 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s3 s7 s10 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l430 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 s6 s10 hγ₀
                        · exact s5_l431 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 s6 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l432 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 h2u s6 s10 hγ₀
                        · exact s5_l433 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 h2u s6 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l434 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 s10 s2 hγ₀
                        · exact s5_l435 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 s10 s2
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l436 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 h2u s10 s2 hγ₀
                        · exact s5_l437 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 h2u s10 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · exact s5_l438 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s6 s10 hγ₀
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s5_l439 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 s11 s10 s2 hγ₀
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l440 d₀ d₁ d₂ d₃ s9 h0u h1l s12 s11 h2u s10 s2 hγ₀
                        · exact s5_l441 d₀ d₁ d₂ d₃ s9 h0u s12 s8 s11 h2u s10 s2
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s5_l442 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u s6 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s5_l443 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 s11 s6 s10
                      · exact s5_l444 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s11 h2u s6 s10
                    · exact s5_l445 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 h2u s10 s2
        · exact s5_l446 d₀ d₁ d₂ d₃ s1 h0u s4 h1u s3 h2u h3l s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · exact s5_l447 d₀ d₁ d₂ d₃ s1 s5 h1l s4 h2l s3 s2 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l448 d₀ d₁ d₂ d₃ s5 h0u h1l s8 h2l s7 s2 s6 hγ₀
                · exact s5_l449 d₀ d₁ d₂ d₃ s5 h0u s8 s4 h2l s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l450 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s7 s3 s2 s6 hγ₀
                · exact s5_l451 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 s3 s2 s6
            · exact s5_l452 d₀ d₁ d₂ d₃ s5 h0u h1l s4 h2l s3 s6 h3u hγ₀
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l453 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l454 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s11 s2 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l455 d₀ d₁ d₂ d₃ s1 s9 s8 s12 s11 s7 s2 s10
                        · exact s5_l456 d₀ d₁ d₂ d₃ s1 s9 s12 h1u s11 s7 s2 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l457 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s11 s10 s6 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l458 d₀ d₁ d₂ d₃ s1 s9 s8 s12 s11 s7 s10 s6
                        · exact s5_l459 d₀ d₁ d₂ d₃ s1 s9 s12 h1u s11 s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l460 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s2 s10 hγ₁
                      · exact s5_l461 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s2 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l462 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s5_l463 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s10 s6
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l464 d₀ d₁ d₂ d₃ s1 s5 s4 s8 s7 s3 s2 s6
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s5_l465 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s7 s3 s2 s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s5_l466 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s7 s11 s10 s6
                      · exact s5_l467 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s11 s3 s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s5_l468 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s7 s3 s2 s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s5_l469 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s7 s11 s10 s6
                      · exact s5_l470 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s3 s10 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l471 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l472 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l473 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s11 s7 s6 s10
                    · exact s5_l474 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s7 s10 h3u hγ₁
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l475 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l476 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s6 s10
                    · exact s5_l477 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s10 h3u hγ₁
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l478 d₀ d₁ d₂ d₃ s1 s5 s4 s8 s7 s3 s6 h3u
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((3 : ℝ) / 8) with s11 | s11
                      · exact s5_l479 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s7 s11 s6 s10
                      · exact s5_l480 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s11 s3 s6 s10
                    · exact s5_l481 d₀ d₁ d₂ d₃ s1 s9 s8 h1u s7 s3 s10 h3u
                  · exact s5_l482 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s7 s3 s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l483 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s5_l484 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s2 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l485 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s5_l486 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s5_l487 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s7 s2 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l488 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s5_l489 d₀ d₁ d₂ d₃ s9 h0u s8 h1u s11 s7 s10 s6
              · exact s5_l490 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s5_l491 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l492 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s5_l493 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s6 s10
                    · exact s5_l494 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s10 h3u hγ₁
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s5_l495 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s6 s10 hγ₁
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s5_l496 d₀ d₁ d₂ d₃ s9 h0u s8 s12 s11 s7 s6 s10
                        · exact s5_l497 d₀ d₁ d₂ d₃ s9 h0u s12 h1u s11 s7 s6 s10
                    · exact s5_l498 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s7 s10 h3u hγ₁
              · exact s5_l499 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 s6 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s5_l500 d₀ d₁ d₂ d₃ s1 s5 h1l s8 s3 s7 s2 s6
                · exact s5_l501 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s3 s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s5_l502 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u s2 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s5_l503 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u s2 s10
                    · exact s5_l504 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u s10 s6
                · exact s5_l505 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s5_l506 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 s6 h3u
              · exact s5_l507 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s7 h2u s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l508 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s2 s10
                        · exact s5_l509 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s2 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l510 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s2 s10
                        · exact s5_l511 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s2 s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l512 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s10 s6
                        · exact s5_l513 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s10 s6
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l514 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s10 s6 hγ₀
                        · exact s5_l515 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s10 s6
                  · exact s5_l516 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s3 s7 s2 s6 hγ₀
                · exact s5_l517 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s3 s7 s2 s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l518 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 s2 s10
                        · exact s5_l519 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 s2 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l520 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 h2u s2 s10
                        · exact s5_l521 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 h2u s2 s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l522 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 s10 s6
                        · exact s5_l523 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 s10 s6
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l524 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 h2u s10 s6
                        · exact s5_l525 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 h2u s10 s6
                  · exact s5_l526 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s2 s6 hγ₀
                · exact s5_l527 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u s2 s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l528 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s6 s10 hγ₀
                        · exact s5_l529 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s6 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l530 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 s7 s6 s10 hγ₀
                        · exact s5_l531 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 s7 s6 s10
                    · rcases le_total d₂ ((5 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l532 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s3 s11 s10 h3u hγ₀
                        · exact s5_l533 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s3 s11 s10 h3u
                      · exact s5_l534 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 s7 s10 h3u hγ₀
                  · exact s5_l535 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s3 s7 s6 h3u hγ₀
                · exact s5_l536 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s3 s7 s6 h3u
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l537 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s7 s11 s6 s10 hγ₀
                        · exact s5_l538 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s7 s11 s6 s10
                      · rcases le_total d₁ ((1 : ℝ) / 8) with s12 | s12
                        · exact s5_l539 d₀ d₁ d₂ d₃ s5 s9 h1l s12 s11 h2u s6 s10 hγ₀
                        · exact s5_l540 d₀ d₁ d₂ d₃ s5 s9 s12 s8 s11 h2u s6 s10
                    · exact s5_l541 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 h2u s10 h3u hγ₀
                  · exact s5_l542 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u s6 h3u hγ₀
                · exact s5_l543 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u s6 h3u
        · exact s5_l544 d₀ d₁ d₂ d₃ s1 h0u s4 h1u s3 h2u s2 h3u

theorem subject6 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 6 := by
  rcases le_total d₀ ((1 : ℝ) / 2) with s1 | s1
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s6_l545 d₀ d₁ d₂ d₃ h0l s1 h1l s4 h2l s3 h3l s2
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l546 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 h3l s6
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l547 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s7 h3l s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l548 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s6_l549 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l550 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 h3l s10 hγ₁
                    · exact s6_l551 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s10 s6 hγ₁
              · exact s6_l552 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · exact s6_l553 d₀ d₁ d₂ d₃ h0l s9 s4 s8 h2l s7 s6 s2
                  · exact s6_l554 d₀ d₁ d₂ d₃ s9 s5 s4 s8 h2l s7 s6 s2
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l555 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l556 d₀ d₁ d₂ d₃ h0l s9 s8 h1u s11 s7 s6 s10 hγ₁
                    · exact s6_l557 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s7 s10 s2 hγ₁
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · rcases le_total d₁ ((7 : ℝ) / 8) with s12 | s12
                        · exact s6_l558 d₀ d₁ d₂ d₃ s9 s5 s8 s12 h2l s11 s6 s10
                        · exact s6_l559 d₀ d₁ d₂ d₃ s9 s5 s12 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l560 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l561 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s6_l562 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s10 s2
              · exact s6_l563 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l564 d₀ d₁ d₂ d₃ s5 s1 s4 s8 h2l s7 h3l s6
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l565 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 h3l s10 hγ₁
                    · exact s6_l566 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l567 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 h3l s10 hγ₁
                    · exact s6_l568 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 s10 s6 hγ₁
              · exact s6_l569 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l570 d₀ d₁ d₂ d₃ s5 s1 s4 s8 h2l s7 s6 s2
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l571 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l572 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l573 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s6_l574 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 s2
                  · rcases le_total d₃ ((3 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l575 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l576 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l577 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s11 s10 s2 hγ₁
                      · exact s6_l578 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s10 s2
              · exact s6_l579 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 s6 s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l580 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 s7 h3l s6
              · exact s6_l581 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s7 h2u h3l s6 hγ₂
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l582 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 s7 s6 s2
              · exact s6_l583 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s7 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l584 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s6_l585 d₀ d₁ d₂ d₃ s5 s1 h1l s8 s7 h2u h3l s6 hγ₂
                · exact s6_l586 d₀ d₁ d₂ d₃ s5 s1 s8 s4 s7 h2u h3l s6 hγ₂
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l587 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 s7 s6 s2
              · exact s6_l588 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s7 h2u s6 s2
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l589 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s3 s7 h3l s6
              · exact s6_l590 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 h2u h3l s6 hγ₂
            · exact s6_l591 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l592 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s3 s7 h3l s6
              · exact s6_l593 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 h2u h3l s6 hγ₂
            · exact s6_l594 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s3 h2u s6 s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s6_l595 d₀ d₁ d₂ d₃ h0l s1 h1l s4 h2l s3 s2 h3u
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l596 d₀ d₁ d₂ d₃ h0l s5 s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s6_l597 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s7 s2 s10 hγ₁
                    · exact s6_l598 d₀ d₁ d₂ d₃ h0l s9 s8 h1u h2l s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l599 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s2 s10 hγ₁
                      · exact s6_l600 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s2 s10
                    · exact s6_l601 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s10 s6 hγ₁
              · exact s6_l602 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l603 d₀ d₁ d₂ d₃ h0l s5 s4 h1u h2l s7 s6 h3u hγ₁
              · exact s6_l604 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s7 s3 s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l605 d₀ d₁ d₂ d₃ s5 s1 s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((3 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l606 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s2 s10 hγ₁
                      · exact s6_l607 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s2 s10
                    · exact s6_l608 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l609 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s11 s2 s10 hγ₁
                      · exact s6_l610 d₀ d₁ d₂ d₃ s9 s1 s8 h1u s11 s7 s2 s10
                    · exact s6_l611 d₀ d₁ d₂ d₃ s9 s1 s8 h1u h2l s7 s10 s6 hγ₁
              · exact s6_l612 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l613 d₀ d₁ d₂ d₃ s5 s1 s4 h1u h2l s7 s6 h3u hγ₁
              · exact s6_l614 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s7 s3 s6 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s6_l615 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s2 s6
            · exact s6_l616 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s6 h3u
          · exact s6_l617 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s2 h3u
        · exact s6_l618 d₀ d₁ d₂ d₃ h0l s1 s4 h1u s3 h2u s2 h3u
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s6_l619 d₀ d₁ d₂ d₃ s1 h0u h1l s4 h2l s3 h3l s2
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l620 d₀ d₁ d₂ d₃ s1 s5 s4 h1u h2l s7 h3l s6 hγ₁
              · exact s6_l621 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l622 d₀ d₁ d₂ d₃ s1 s5 s4 h1u h2l s7 s6 s2 hγ₁
              · exact s6_l623 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l624 d₀ d₁ d₂ d₃ s5 h0u s4 h1u h2l s7 h3l s6 hγ₁
              · exact s6_l625 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 h3l s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · exact s6_l626 d₀ d₁ d₂ d₃ s5 h0u s4 h1u h2l s7 s6 s2 hγ₁
              · exact s6_l627 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 s6 s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s6_l628 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s3 s7 h3l s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l629 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 h3l s10
                    · exact s6_l630 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s3 s7 s10 s6
                · exact s6_l631 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l632 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u h3l s10 hγ₂
                    · exact s6_l633 d₀ d₁ d₂ d₃ s1 s9 h1l s8 s7 h2u s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s6_l634 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 s11 h3l s10
                      · exact s6_l635 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s11 h2u h3l s10 hγ₂
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s6_l636 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 s11 s10 s6
                      · exact s6_l637 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s11 h2u s10 s6 hγ₂
                · exact s6_l638 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u h3l s6 hγ₂
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l639 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 s6 s2
              · exact s6_l640 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s7 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s6_l641 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s3 s7 h3l s6
                · exact s6_l642 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s6_l643 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s11 h3l s10
                      · exact s6_l644 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 h2u h3l s10 hγ₂
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s6_l645 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s7 s11 s10 s6
                      · exact s6_l646 d₀ d₁ d₂ d₃ s5 s9 h1l s8 s11 h2u s10 s6 hγ₂
                  · exact s6_l647 d₀ d₁ d₂ d₃ s9 h0u h1l s8 s7 h2u h3l s6 hγ₂
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s6_l648 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u h3l s6 hγ₂
                  · exact s6_l649 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 h2u h3l s6 hγ₂
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l650 d₀ d₁ d₂ d₃ s5 h0u h1l s4 s3 s7 s6 s2
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s6_l651 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s7 h2u s6 s2
                · exact s6_l652 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s7 h2u s6 s2
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l653 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 s7 h3l s6
              · exact s6_l654 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 h2u h3l s6 hγ₂
            · exact s6_l655 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l656 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 s7 h3l s6
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s6_l657 d₀ d₁ d₂ d₃ s5 s9 s4 s8 s7 h2u h3l s6 hγ₂
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s6_l658 d₀ d₁ d₂ d₃ s9 h0u s4 s8 s7 h2u h3l s10 hγ₂
                    · exact s6_l659 d₀ d₁ d₂ d₃ s9 h0u s4 s8 s7 h2u s10 s6
                · exact s6_l660 d₀ d₁ d₂ d₃ s5 h0u s8 h1u s7 h2u h3l s6 hγ₂
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s6_l661 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 s7 s6 s2
              · exact s6_l662 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 h2u s6 s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · exact s6_l663 d₀ d₁ d₂ d₃ s1 h0u h1l s4 h2l s3 s2 h3u
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l664 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s6_l665 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s7 s2 s10 hγ₁
                    · exact s6_l666 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s7 s10 s6 hγ₁
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s6_l667 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s2 s10 hγ₁
                    · exact s6_l668 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s10 s6 hγ₁
              · exact s6_l669 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l670 d₀ d₁ d₂ d₃ s1 s5 s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((5 : ℝ) / 8) with s9 | s9
                  · exact s6_l671 d₀ d₁ d₂ d₃ s1 s9 s8 h1u h2l s7 s6 h3u hγ₁
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · exact s6_l672 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s7 s6 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l673 d₀ d₁ d₂ d₃ s9 s5 s8 h1u h2l s11 s10 h3u hγ₁
                      · exact s6_l674 d₀ d₁ d₂ d₃ s9 s5 s8 h1u s11 s7 s10 h3u
              · exact s6_l675 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s7 s3 s6 h3u
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l676 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 s2 s6
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s6_l677 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s7 s2 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l678 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s6_l679 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 s6
                  · rcases le_total d₃ ((5 : ℝ) / 8) with s10 | s10
                    · exact s6_l680 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s7 s2 s10 hγ₁
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l681 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s10 s6 hγ₁
                      · exact s6_l682 d₀ d₁ d₂ d₃ s9 h0u s8 h1u s11 s7 s10 s6
              · exact s6_l683 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 s2 s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · exact s6_l684 d₀ d₁ d₂ d₃ s5 h0u s4 s8 h2l s7 s6 h3u
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l685 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l686 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s6 s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l687 d₀ d₁ d₂ d₃ s5 s9 s8 h1u h2l s11 s10 h3u hγ₁
                      · exact s6_l688 d₀ d₁ d₂ d₃ s5 s9 s8 h1u s11 s7 s10 h3u
                  · rcases le_total d₃ ((7 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((1 : ℝ) / 8) with s11 | s11
                      · exact s6_l689 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s11 s6 s10 hγ₁
                      · exact s6_l690 d₀ d₁ d₂ d₃ s9 h0u s8 h1u s11 s7 s6 s10
                    · exact s6_l691 d₀ d₁ d₂ d₃ s9 h0u s8 h1u h2l s7 s10 h3u hγ₁
              · exact s6_l692 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s7 s3 s6 h3u
      · exact s6_l693 d₀ d₁ d₂ d₃ s1 h0u h1l h1u s3 h2u s2 h3u

theorem subject7 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs84 d₀ d₁ d₂ d₃) 7 := by
  rcases le_total d₀ ((1 : ℝ) / 2) with s1 | s1
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((1 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s7_l694 d₀ d₁ d₂ d₃ h0l s9 h1l s8 h2l s7 h3l s10
                    · exact s7_l695 d₀ d₁ d₂ d₃ h0l s9 h1l s8 h2l s7 s10 s6
                  · exact s7_l696 d₀ d₁ d₂ d₃ s9 s5 h1l s8 h2l s7 h3l s6
                · exact s7_l697 d₀ d₁ d₂ d₃ h0l s5 s8 s4 h2l s7 h3l s6
              · exact s7_l698 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s7 s3 h3l s6
            · exact s7_l699 d₀ d₁ d₂ d₃ h0l s5 h1l s4 h2l s3 s6 s2
          · exact s7_l700 d₀ d₁ d₂ d₃ s5 s1 h1l s4 h2l s3 h3l s2
        · exact s7_l701 d₀ d₁ d₂ d₃ h0l s1 s4 h1u h2l s3 h3l s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s7_l702 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((1 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s7_l703 d₀ d₁ d₂ d₃ h0l s9 h1l s8 s7 h2u h3l s10 hγ₂
                    · exact s7_l704 d₀ d₁ d₂ d₃ h0l s9 h1l s8 s7 h2u s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s7_l705 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u h3l s10 hγ₂
                    · exact s7_l706 d₀ d₁ d₂ d₃ s9 s5 h1l s8 s7 h2u s10 s6
                · exact s7_l707 d₀ d₁ d₂ d₃ h0l s5 s8 s4 s7 h2u h3l s6 hγ₂
            · exact s7_l708 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s7_l709 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s7_l710 d₀ d₁ d₂ d₃ s5 s1 h1l s8 s7 h2u h3l s6 hγ₂
                · exact s7_l711 d₀ d₁ d₂ d₃ s5 s1 s8 s4 s7 h2u h3l s6 hγ₂
            · exact s7_l712 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s6 s2
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · exact s7_l713 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s3 h2u h3l s6 hγ₂
            · exact s7_l714 d₀ d₁ d₂ d₃ h0l s5 s4 h1u s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · exact s7_l715 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s3 h2u h3l s6 hγ₂
            · exact s7_l716 d₀ d₁ d₂ d₃ s5 s1 s4 h1u s3 h2u s6 s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · exact s7_l717 d₀ d₁ d₂ d₃ h0l s5 h1l s4 h2l s3 s2 h3u
          · exact s7_l718 d₀ d₁ d₂ d₃ s5 s1 h1l s4 h2l s3 s2 h3u
        · exact s7_l719 d₀ d₁ d₂ d₃ h0l s1 s4 h1u h2l s3 s2 h3u
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((1 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((3 : ℝ) / 4) with s6 | s6
            · exact s7_l720 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s2 s6
            · exact s7_l721 d₀ d₁ d₂ d₃ h0l s5 h1l s4 s3 h2u s6 h3u
          · exact s7_l722 d₀ d₁ d₂ d₃ s5 s1 h1l s4 s3 h2u s2 h3u
        · exact s7_l723 d₀ d₁ d₂ d₃ h0l s1 s4 h1u s3 h2u s2 h3u
  · rcases le_total d₃ ((1 : ℝ) / 2) with s2 | s2
    · rcases le_total d₂ ((1 : ℝ) / 2) with s3 | s3
      · exact s7_l724 d₀ d₁ d₂ d₃ s1 h0u h1l h1u h2l s3 h3l s2
      · rcases le_total d₁ ((1 : ℝ) / 2) with s4 | s4
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s7_l725 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s7_l726 d₀ d₁ d₂ d₃ s1 s5 h1l s8 s7 h2u h3l s6 hγ₂
                · exact s7_l727 d₀ d₁ d₂ d₃ s1 s5 s8 s4 s7 h2u h3l s6 hγ₂
            · exact s7_l728 d₀ d₁ d₂ d₃ s1 s5 h1l s4 s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s7_l729 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s3 s7 h3l s6
                · exact s7_l730 d₀ d₁ d₂ d₃ s5 h0u s8 s4 s3 s7 h3l s6
              · rcases le_total d₁ ((1 : ℝ) / 4) with s8 | s8
                · exact s7_l731 d₀ d₁ d₂ d₃ s5 h0u h1l s8 s7 h2u h3l s6 hγ₂
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s7_l732 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u h3l s10 hγ₂
                    · exact s7_l733 d₀ d₁ d₂ d₃ s5 s9 s8 s4 s7 h2u s10 s6
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · rcases le_total d₂ ((7 : ℝ) / 8) with s11 | s11
                      · exact s7_l734 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 s11 h3l s10
                      · exact s7_l735 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s11 h2u h3l s10 hγ₂
                    · exact s7_l736 d₀ d₁ d₂ d₃ s9 h0u s8 s4 s7 h2u s10 s6
            · exact s7_l737 d₀ d₁ d₂ d₃ s5 h0u h1l s4 s3 h2u s6 s2
        · rcases le_total d₀ ((3 : ℝ) / 4) with s5 | s5
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · exact s7_l738 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u h3l s6 hγ₂
            · exact s7_l739 d₀ d₁ d₂ d₃ s1 s5 s4 h1u s3 h2u s6 s2
          · rcases le_total d₃ ((1 : ℝ) / 4) with s6 | s6
            · rcases le_total d₂ ((3 : ℝ) / 4) with s7 | s7
              · exact s7_l740 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 s7 h3l s6
              · rcases le_total d₁ ((3 : ℝ) / 4) with s8 | s8
                · rcases le_total d₀ ((7 : ℝ) / 8) with s9 | s9
                  · exact s7_l741 d₀ d₁ d₂ d₃ s5 s9 s4 s8 s7 h2u h3l s6 hγ₂
                  · rcases le_total d₃ ((1 : ℝ) / 8) with s10 | s10
                    · exact s7_l742 d₀ d₁ d₂ d₃ s9 h0u s4 s8 s7 h2u h3l s10 hγ₂
                    · exact s7_l743 d₀ d₁ d₂ d₃ s9 h0u s4 s8 s7 h2u s10 s6
                · exact s7_l744 d₀ d₁ d₂ d₃ s5 h0u s8 h1u s7 h2u h3l s6 hγ₂
            · exact s7_l745 d₀ d₁ d₂ d₃ s5 h0u s4 h1u s3 h2u s6 s2
    · exact s7_l746 d₀ d₁ d₂ d₃ s1 h0u h1l h1u h2l h2u s2 h3u

/-- **The order-eight four-coordinate box.**  Every runner of `(1, 2, 3, 4, 5 + d₀, 6 + d₁, 7 + d₂, 8 + d₃)` is
lonely at some positive time, for all `0 ≤ dᵢ ≤ 1` with the three adjacent displaced gaps positive. -/
theorem box84 (d₀ d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₀) (h0u : d₀ ≤ 1) (h1l : 0 ≤ d₁) (h1u : d₁ ≤ 1) (h2l : 0 ≤ d₂) (h2u : d₂ ≤ 1) (h3l : 0 ≤ d₃) (h3u : d₃ ≤ 1)
    (hγ₀ : 0 < 1 + d₁ - d₀) (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : ∀ k : Fin 8, LonelyForSubject (bs84 d₀ d₁ d₂ d₃) k := by
  intro k; fin_cases k
  · exact subject0 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject1 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject2 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject3 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject4 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject5 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject6 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂
  · exact subject7 d₀ d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u h3l h3u hγ₀ hγ₁ hγ₂

end LRC.SpecN.GridBox84
