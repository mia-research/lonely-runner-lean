import LonelyRunner.LRC.Spec.GridBox83_0
import LonelyRunner.LRC.Spec.GridBox83_1
import LonelyRunner.LRC.Spec.GridBox83_2
import LonelyRunner.LRC.Spec.GridBox83_3
import LonelyRunner.LRC.Spec.GridBox83_4
import LonelyRunner.LRC.Spec.GridBox83_5
import LonelyRunner.LRC.Spec.GridBox83_6

/-!
# The order-eight three-coordinate GRID box, every subject (E1097)

Speeds `(1, 2, 3, 4, 5, 6 + d₁, 7 + d₂, 8 + d₃)`, `0 ≤ dᵢ ≤ 1`, gaps `1 + d₂ − d₁ > 0` and `1 + d₃ − d₂ > 0`.
Trees over the cover of `box3_cell_cert_v1`; leaves in `GridBox83_*`.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.GridBox83

open LRC.SpecN LRC.SpecN.GridBox

theorem subject0 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 0 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · exact s0_l0 d₁ d₂ d₃ h0l s10 h1l s11 h2l s12
  · exact s0_l1 d₁ d₂ d₃ h0l s10 h1l s11 s12 h2u
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s0_l2 d₁ d₂ d₃ h0l s20 s11 s21 h2l s22
    · exact s0_l3 d₁ d₂ d₃ h0l s20 s11 s21 s22 s12
    · exact s0_l4 d₁ d₂ d₃ h0l s20 s21 h1u h2l s22
    · exact s0_l5 d₁ d₂ d₃ h0l s20 s21 h1u s22 s12
    · exact s0_l6 d₁ d₂ d₃ s20 s10 s11 s21 h2l s22
    · exact s0_l7 d₁ d₂ d₃ s20 s10 s11 s21 s22 s12
    · exact s0_l8 d₁ d₂ d₃ s20 s10 s21 h1u h2l s22
    · exact s0_l9 d₁ d₂ d₃ s20 s10 s21 h1u s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s0_l10 d₁ d₂ d₃ h0l s30 s11 s31 s12 s32
      · exact s0_l11 d₁ d₂ d₃ h0l s30 s11 s31 s32 s22
      · exact s0_l12 d₁ d₂ d₃ h0l s30 s31 s21 s12 s32
      · exact s0_l13 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s0_l14 d₁ d₂ d₃ s30 s20 s11 s31 s12 s32
      · exact s0_l15 d₁ d₂ d₃ s30 s20 s11 s31 s32 s22
      · exact s0_l16 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s0_l17 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · exact s0_l18 d₁ d₂ d₃ h0l s20 s11 s21 s22 h2u
    · exact s0_l19 d₁ d₂ d₃ h0l s20 s21 h1u s12 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s0_l20 d₁ d₂ d₃ h0l s30 s21 s31 s22 s32
      · exact s0_l21 d₁ d₂ d₃ h0l s30 s21 s31 s32 h2u
      · exact s0_l22 d₁ d₂ d₃ h0l s30 s31 h1u s22 s32
      · exact s0_l23 d₁ d₂ d₃ h0l s30 s31 h1u s32 h2u
      · exact s0_l24 d₁ d₂ d₃ s30 s20 s21 s31 s22 s32
      · exact s0_l25 d₁ d₂ d₃ s30 s20 s21 s31 s32 h2u
      · exact s0_l26 d₁ d₂ d₃ s30 s20 s31 h1u s22 s32
      · exact s0_l27 d₁ d₂ d₃ s30 s20 s31 h1u s32 h2u
    · exact s0_l28 d₁ d₂ d₃ s20 s10 s11 s21 s12 s22
    · exact s0_l29 d₁ d₂ d₃ s20 s10 s11 s21 s22 h2u
    · exact s0_l30 d₁ d₂ d₃ s20 s10 s21 h1u s12 s22
    · exact s0_l31 d₁ d₂ d₃ s20 s10 s21 h1u s22 h2u
  · exact s0_l32 d₁ d₂ d₃ s10 h0u h1l s11 h2l s12
  · exact s0_l33 d₁ d₂ d₃ s10 h0u h1l s11 s12 h2u
  · exact s0_l34 d₁ d₂ d₃ s10 h0u s11 h1u h2l s12
  · exact s0_l35 d₁ d₂ d₃ s10 h0u s11 h1u s12 h2u

theorem subject1 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 1 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · exact s1_l36 d₁ d₂ d₃ h0l s10 h1l s11 h2l s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s1_l37 d₁ d₂ d₃ h0l s20 h1l s21 s12 s22
    · exact s1_l38 d₁ d₂ d₃ h0l s20 h1l s21 s22 h2u
    · exact s1_l39 d₁ d₂ d₃ h0l s20 s21 s11 s12 s22
    · exact s1_l40 d₁ d₂ d₃ h0l s20 s21 s11 s22 h2u
    · exact s1_l41 d₁ d₂ d₃ s20 s10 h1l s21 s12 s22
    · exact s1_l42 d₁ d₂ d₃ s20 s10 h1l s21 s22 h2u
    · exact s1_l43 d₁ d₂ d₃ s20 s10 s21 s11 s12 s22
    · exact s1_l44 d₁ d₂ d₃ s20 s10 s21 s11 s22 h2u
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s1_l45 d₁ d₂ d₃ h0l s30 s11 s31 h2l s32
      · exact s1_l46 d₁ d₂ d₃ h0l s30 s11 s31 s32 s22
      · exact s1_l47 d₁ d₂ d₃ h0l s30 s31 s21 h2l s32
      · exact s1_l48 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s1_l49 d₁ d₂ d₃ s30 s20 s11 s31 h2l s32
      · exact s1_l50 d₁ d₂ d₃ s30 s20 s11 s31 s32 s22
      · exact s1_l51 d₁ d₂ d₃ s30 s20 s31 s21 h2l s32
      · exact s1_l52 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · exact s1_l53 d₁ d₂ d₃ h0l s20 s11 s21 s22 s12
    · exact s1_l54 d₁ d₂ d₃ h0l s20 s21 h1u h2l s22
    · exact s1_l55 d₁ d₂ d₃ h0l s20 s21 h1u s22 s12
    · exact s1_l56 d₁ d₂ d₃ s20 s10 s11 s21 h2l s22
    · exact s1_l57 d₁ d₂ d₃ s20 s10 s11 s21 s22 s12
    · exact s1_l58 d₁ d₂ d₃ s20 s10 s21 h1u h2l s22
    · exact s1_l59 d₁ d₂ d₃ s20 s10 s21 h1u s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s1_l60 d₁ d₂ d₃ h0l s30 s11 s31 s12 s32
      · exact s1_l61 d₁ d₂ d₃ h0l s30 s11 s31 s32 s22
      · exact s1_l62 d₁ d₂ d₃ h0l s30 s31 s21 s12 s32
      · exact s1_l63 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s1_l64 d₁ d₂ d₃ s30 s20 s11 s31 s12 s32
      · exact s1_l65 d₁ d₂ d₃ s30 s20 s11 s31 s32 s22
      · exact s1_l66 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s1_l67 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · exact s1_l68 d₁ d₂ d₃ h0l s20 s11 s21 s22 h2u
    · exact s1_l69 d₁ d₂ d₃ h0l s20 s21 h1u s12 s22
    · exact s1_l70 d₁ d₂ d₃ h0l s20 s21 h1u s22 h2u
    · exact s1_l71 d₁ d₂ d₃ s20 s10 s11 s21 s12 s22
    · exact s1_l72 d₁ d₂ d₃ s20 s10 s11 s21 s22 h2u
    · exact s1_l73 d₁ d₂ d₃ s20 s10 s21 h1u s12 s22
    · exact s1_l74 d₁ d₂ d₃ s20 s10 s21 h1u s22 h2u
  · exact s1_l75 d₁ d₂ d₃ s10 h0u h1l s11 h2l s12
  · exact s1_l76 d₁ d₂ d₃ s10 h0u h1l s11 s12 h2u
  · exact s1_l77 d₁ d₂ d₃ s10 h0u s11 h1u h2l s12
  · exact s1_l78 d₁ d₂ d₃ s10 h0u s11 h1u s12 h2u

theorem subject2 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 2 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((1 : ℝ) / 16) with s42 | s42
        · rcases le_total d₁ ((1 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((1 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((1 : ℝ) / 32) with s52 | s52
          · rcases le_total d₁ ((1 : ℝ) / 64) with s60 | s60 <;> rcases le_total d₂ ((1 : ℝ) / 64) with s61 | s61 <;> rcases le_total d₃ ((1 : ℝ) / 64) with s62 | s62
            · exact s2_l79 d₁ d₂ d₃ h0l s60 h1l s61 h2l s62
            · exact s2_l80 d₁ d₂ d₃ h0l s60 h1l s61 s62 s52
            · exact s2_l81 d₁ d₂ d₃ h0l s60 s61 s51 h2l s62
            · exact s2_l82 d₁ d₂ d₃ h0l s60 s61 s51 s62 s52
            · exact s2_l83 d₁ d₂ d₃ s60 s50 h1l s61 h2l s62
            · exact s2_l84 d₁ d₂ d₃ s60 s50 h1l s61 s62 s52
            · exact s2_l85 d₁ d₂ d₃ s60 s50 s61 s51 h2l s62
            · exact s2_l86 d₁ d₂ d₃ s60 s50 s61 s51 s62 s52
          · exact s2_l87 d₁ d₂ d₃ h0l s50 h1l s51 s52 s42
          · exact s2_l88 d₁ d₂ d₃ h0l s50 s51 s41 h2l s52
          · exact s2_l89 d₁ d₂ d₃ h0l s50 s51 s41 s52 s42
          · exact s2_l90 d₁ d₂ d₃ s50 s40 h1l s51 h2l s52
          · exact s2_l91 d₁ d₂ d₃ s50 s40 h1l s51 s52 s42
          · exact s2_l92 d₁ d₂ d₃ s50 s40 s51 s41 h2l s52
          · exact s2_l93 d₁ d₂ d₃ s50 s40 s51 s41 s52 s42
        · rcases le_total d₁ ((1 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((1 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((3 : ℝ) / 32) with s52 | s52
          · exact s2_l94 d₁ d₂ d₃ h0l s50 h1l s51 s42 s52
          · exact s2_l95 d₁ d₂ d₃ h0l s50 h1l s51 s52 s32
          · exact s2_l96 d₁ d₂ d₃ h0l s50 s51 s41 s42 s52
          · exact s2_l97 d₁ d₂ d₃ h0l s50 s51 s41 s52 s32
          · exact s2_l98 d₁ d₂ d₃ s50 s40 h1l s51 s42 s52
          · exact s2_l99 d₁ d₂ d₃ s50 s40 h1l s51 s52 s32
          · exact s2_l100 d₁ d₂ d₃ s50 s40 s51 s41 s42 s52
          · exact s2_l101 d₁ d₂ d₃ s50 s40 s51 s41 s52 s32
        · exact s2_l102 d₁ d₂ d₃ h0l s40 s41 s31 h2l s42
        · exact s2_l103 d₁ d₂ d₃ h0l s40 s41 s31 s42 s32
        · exact s2_l104 d₁ d₂ d₃ s40 s30 h1l s41 h2l s42
        · exact s2_l105 d₁ d₂ d₃ s40 s30 h1l s41 s42 s32
        · exact s2_l106 d₁ d₂ d₃ s40 s30 s41 s31 h2l s42
        · exact s2_l107 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((3 : ℝ) / 16) with s42 | s42
        · rcases le_total d₁ ((1 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((1 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((5 : ℝ) / 32) with s52 | s52
          · exact s2_l108 d₁ d₂ d₃ h0l s50 h1l s51 s32 s52
          · exact s2_l109 d₁ d₂ d₃ h0l s50 h1l s51 s52 s42
          · exact s2_l110 d₁ d₂ d₃ h0l s50 s51 s41 s32 s52
          · exact s2_l111 d₁ d₂ d₃ h0l s50 s51 s41 s52 s42
          · exact s2_l112 d₁ d₂ d₃ s50 s40 h1l s51 s32 s52
          · exact s2_l113 d₁ d₂ d₃ s50 s40 h1l s51 s52 s42
          · exact s2_l114 d₁ d₂ d₃ s50 s40 s51 s41 s32 s52
          · exact s2_l115 d₁ d₂ d₃ s50 s40 s51 s41 s52 s42
        · exact s2_l116 d₁ d₂ d₃ h0l s40 h1l s41 s42 s22
        · exact s2_l117 d₁ d₂ d₃ h0l s40 s41 s31 s32 s42
        · exact s2_l118 d₁ d₂ d₃ h0l s40 s41 s31 s42 s22
        · exact s2_l119 d₁ d₂ d₃ s40 s30 h1l s41 s32 s42
        · exact s2_l120 d₁ d₂ d₃ s40 s30 h1l s41 s42 s22
        · exact s2_l121 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s2_l122 d₁ d₂ d₃ s40 s30 s41 s31 s42 s22
      · exact s2_l123 d₁ d₂ d₃ h0l s30 s31 s21 h2l s32
      · exact s2_l124 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s2_l125 d₁ d₂ d₃ s30 s20 h1l s31 h2l s32
      · exact s2_l126 d₁ d₂ d₃ s30 s20 h1l s31 s32 s22
      · exact s2_l127 d₁ d₂ d₃ s30 s20 s31 s21 h2l s32
      · exact s2_l128 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · exact s2_l129 d₁ d₂ d₃ h0l s30 h1l s31 s22 s32
      · exact s2_l130 d₁ d₂ d₃ h0l s30 h1l s31 s32 s12
      · exact s2_l131 d₁ d₂ d₃ h0l s30 s31 s21 s22 s32
      · exact s2_l132 d₁ d₂ d₃ h0l s30 s31 s21 s32 s12
      · exact s2_l133 d₁ d₂ d₃ s30 s20 h1l s31 s22 s32
      · exact s2_l134 d₁ d₂ d₃ s30 s20 h1l s31 s32 s12
      · exact s2_l135 d₁ d₂ d₃ s30 s20 s31 s21 s22 s32
      · rcases le_total d₁ ((3 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((7 : ℝ) / 16) with s42 | s42
        · exact s2_l136 d₁ d₂ d₃ s30 s40 s31 s41 s32 s42
        · exact s2_l137 d₁ d₂ d₃ s30 s40 s31 s41 s42 s12
        · exact s2_l138 d₁ d₂ d₃ s30 s40 s41 s21 s32 s42
        · exact s2_l139 d₁ d₂ d₃ s30 s40 s41 s21 s42 s12
        · exact s2_l140 d₁ d₂ d₃ s40 s20 s31 s41 s32 s42
        · exact s2_l141 d₁ d₂ d₃ s40 s20 s31 s41 s42 s12
        · exact s2_l142 d₁ d₂ d₃ s40 s20 s41 s21 s32 s42
        · exact s2_l143 d₁ d₂ d₃ s40 s20 s41 s21 s42 s12
    · exact s2_l144 d₁ d₂ d₃ h0l s20 s21 s11 h2l s22
    · exact s2_l145 d₁ d₂ d₃ h0l s20 s21 s11 s22 s12
    · exact s2_l146 d₁ d₂ d₃ s20 s10 h1l s21 h2l s22
    · exact s2_l147 d₁ d₂ d₃ s20 s10 h1l s21 s22 s12
    · exact s2_l148 d₁ d₂ d₃ s20 s10 s21 s11 h2l s22
    · exact s2_l149 d₁ d₂ d₃ s20 s10 s21 s11 s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s2_l150 d₁ d₂ d₃ h0l s30 h1l s31 s12 s32
      · exact s2_l151 d₁ d₂ d₃ h0l s30 h1l s31 s32 s22
      · exact s2_l152 d₁ d₂ d₃ h0l s30 s31 s21 s12 s32
      · exact s2_l153 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s2_l154 d₁ d₂ d₃ s30 s20 h1l s31 s12 s32
      · exact s2_l155 d₁ d₂ d₃ s30 s20 h1l s31 s32 s22
      · exact s2_l156 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s2_l157 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · exact s2_l158 d₁ d₂ d₃ h0l s20 h1l s21 s22 h2u
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((5 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((9 : ℝ) / 16) with s42 | s42
        · exact s2_l159 d₁ d₂ d₃ h0l s40 s21 s41 s12 s42
        · exact s2_l160 d₁ d₂ d₃ h0l s40 s21 s41 s42 s32
        · exact s2_l161 d₁ d₂ d₃ h0l s40 s41 s31 s12 s42
        · exact s2_l162 d₁ d₂ d₃ h0l s40 s41 s31 s42 s32
        · exact s2_l163 d₁ d₂ d₃ s40 s30 s21 s41 s12 s42
        · exact s2_l164 d₁ d₂ d₃ s40 s30 s21 s41 s42 s32
        · exact s2_l165 d₁ d₂ d₃ s40 s30 s41 s31 s12 s42
        · exact s2_l166 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · exact s2_l167 d₁ d₂ d₃ h0l s30 s21 s31 s32 s22
      · exact s2_l168 d₁ d₂ d₃ h0l s30 s31 s11 s12 s32
      · exact s2_l169 d₁ d₂ d₃ h0l s30 s31 s11 s32 s22
      · exact s2_l170 d₁ d₂ d₃ s30 s20 s21 s31 s12 s32
      · exact s2_l171 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s2_l172 d₁ d₂ d₃ s30 s20 s31 s11 s12 s32
      · rcases le_total d₁ ((3 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((7 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((11 : ℝ) / 16) with s42 | s42
        · exact s2_l173 d₁ d₂ d₃ s30 s40 s31 s41 s32 s42
        · exact s2_l174 d₁ d₂ d₃ s30 s40 s31 s41 s42 s22
        · exact s2_l175 d₁ d₂ d₃ s30 s40 s41 s11 s32 s42
        · exact s2_l176 d₁ d₂ d₃ s30 s40 s41 s11 s42 s22
        · exact s2_l177 d₁ d₂ d₃ s40 s20 s31 s41 s32 s42
        · exact s2_l178 d₁ d₂ d₃ s40 s20 s31 s41 s42 s22
        · exact s2_l179 d₁ d₂ d₃ s40 s20 s41 s11 s32 s42
        · exact s2_l180 d₁ d₂ d₃ s40 s20 s41 s11 s42 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s2_l181 d₁ d₂ d₃ h0l s30 s21 s31 s22 s32
      · exact s2_l182 d₁ d₂ d₃ h0l s30 s21 s31 s32 h2u
      · exact s2_l183 d₁ d₂ d₃ h0l s30 s31 s11 s22 s32
      · exact s2_l184 d₁ d₂ d₃ h0l s30 s31 s11 s32 h2u
      · exact s2_l185 d₁ d₂ d₃ s30 s20 s21 s31 s22 s32
      · exact s2_l186 d₁ d₂ d₃ s30 s20 s21 s31 s32 h2u
      · exact s2_l187 d₁ d₂ d₃ s30 s20 s31 s11 s22 s32
      · exact s2_l188 d₁ d₂ d₃ s30 s20 s31 s11 s32 h2u
    · exact s2_l189 d₁ d₂ d₃ s20 s10 h1l s21 s12 s22
    · exact s2_l190 d₁ d₂ d₃ s20 s10 h1l s21 s22 h2u
    · exact s2_l191 d₁ d₂ d₃ s20 s10 s21 s11 s12 s22
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s2_l192 d₁ d₂ d₃ s20 s30 s21 s31 s22 s32
      · exact s2_l193 d₁ d₂ d₃ s20 s30 s21 s31 s32 h2u
      · exact s2_l194 d₁ d₂ d₃ s20 s30 s31 s11 s22 s32
      · exact s2_l195 d₁ d₂ d₃ s20 s30 s31 s11 s32 h2u
      · exact s2_l196 d₁ d₂ d₃ s30 s10 s21 s31 s22 s32
      · exact s2_l197 d₁ d₂ d₃ s30 s10 s21 s31 s32 h2u
      · exact s2_l198 d₁ d₂ d₃ s30 s10 s31 s11 s22 s32
      · exact s2_l199 d₁ d₂ d₃ s30 s10 s31 s11 s32 h2u
  · exact s2_l200 d₁ d₂ d₃ h0l s10 s11 h1u h2l s12
  · exact s2_l201 d₁ d₂ d₃ h0l s10 s11 h1u s12 h2u
  · exact s2_l202 d₁ d₂ d₃ s10 h0u h1l s11 h2l s12
  · exact s2_l203 d₁ d₂ d₃ s10 h0u h1l s11 s12 h2u
  · exact s2_l204 d₁ d₂ d₃ s10 h0u s11 h1u h2l s12
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s2_l205 d₁ d₂ d₃ s10 s20 s11 s21 s12 s22
    · exact s2_l206 d₁ d₂ d₃ s10 s20 s11 s21 s22 h2u
    · exact s2_l207 d₁ d₂ d₃ s10 s20 s21 h1u s12 s22
    · exact s2_l208 d₁ d₂ d₃ s10 s20 s21 h1u s22 h2u
    · exact s2_l209 d₁ d₂ d₃ s20 h0u s11 s21 s12 s22
    · exact s2_l210 d₁ d₂ d₃ s20 h0u s11 s21 s22 h2u
    · exact s2_l211 d₁ d₂ d₃ s20 h0u s21 h1u s12 s22
    · exact s2_l212 d₁ d₂ d₃ s20 h0u s21 h1u s22 h2u

theorem subject3 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 3 := by
  exact s3_l213 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u

theorem subject4 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 4 := by
  exact s4_l214 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u

theorem subject5 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 5 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s5_l215 d₁ d₂ d₃ h0l s20 h1l s21 h2l s22
    · exact s5_l216 d₁ d₂ d₃ h0l s20 h1l s21 s22 s12
    · exact s5_l217 d₁ d₂ d₃ h0l s20 s21 s11 h2l s22
    · exact s5_l218 d₁ d₂ d₃ h0l s20 s21 s11 s22 s12
    · exact s5_l219 d₁ d₂ d₃ s20 s10 h1l s21 h2l s22
    · exact s5_l220 d₁ d₂ d₃ s20 s10 h1l s21 s22 s12
    · exact s5_l221 d₁ d₂ d₃ s20 s10 s21 s11 h2l s22
    · exact s5_l222 d₁ d₂ d₃ s20 s10 s21 s11 s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s5_l223 d₁ d₂ d₃ h0l s20 h1l s21 s12 s22
    · exact s5_l224 d₁ d₂ d₃ h0l s20 h1l s21 s22 h2u
    · exact s5_l225 d₁ d₂ d₃ h0l s20 s21 s11 s12 s22
    · exact s5_l226 d₁ d₂ d₃ h0l s20 s21 s11 s22 h2u
    · exact s5_l227 d₁ d₂ d₃ s20 s10 h1l s21 s12 s22
    · exact s5_l228 d₁ d₂ d₃ s20 s10 h1l s21 s22 h2u
    · exact s5_l229 d₁ d₂ d₃ s20 s10 s21 s11 s12 s22
    · exact s5_l230 d₁ d₂ d₃ s20 s10 s21 s11 s22 h2u
  · exact s5_l231 d₁ d₂ d₃ h0l s10 s11 h1u h2l s12
  · exact s5_l232 d₁ d₂ d₃ h0l s10 s11 h1u s12 h2u
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s5_l233 d₁ d₂ d₃ s10 s20 h1l s21 h2l s22
    · exact s5_l234 d₁ d₂ d₃ s10 s20 h1l s21 s22 s12
    · exact s5_l235 d₁ d₂ d₃ s10 s20 s21 s11 h2l s22
    · exact s5_l236 d₁ d₂ d₃ s10 s20 s21 s11 s22 s12
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s5_l237 d₁ d₂ d₃ s20 s30 h1l s31 h2l s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((3 : ℝ) / 16) with s42 | s42
        · exact s5_l238 d₁ d₂ d₃ s20 s40 h1l s41 s32 s42
        · exact s5_l239 d₁ d₂ d₃ s20 s40 h1l s41 s42 s22
        · exact s5_l240 d₁ d₂ d₃ s20 s40 s41 s31 s32 s42
        · exact s5_l241 d₁ d₂ d₃ s20 s40 s41 s31 s42 s22
        · exact s5_l242 d₁ d₂ d₃ s40 s30 h1l s41 s32 s42 hγ₁
        · exact s5_l243 d₁ d₂ d₃ s40 s30 h1l s41 s42 s22 hγ₁
        · exact s5_l244 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s5_l245 d₁ d₂ d₃ s40 s30 s41 s31 s42 s22
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((1 : ℝ) / 16) with s42 | s42
        · exact s5_l246 d₁ d₂ d₃ s20 s40 s31 s41 h2l s42
        · exact s5_l247 d₁ d₂ d₃ s20 s40 s31 s41 s42 s32
        · exact s5_l248 d₁ d₂ d₃ s20 s40 s41 s21 h2l s42
        · exact s5_l249 d₁ d₂ d₃ s20 s40 s41 s21 s42 s32
        · exact s5_l250 d₁ d₂ d₃ s40 s30 s31 s41 h2l s42
        · exact s5_l251 d₁ d₂ d₃ s40 s30 s31 s41 s42 s32
        · exact s5_l252 d₁ d₂ d₃ s40 s30 s41 s21 h2l s42
        · exact s5_l253 d₁ d₂ d₃ s40 s30 s41 s21 s42 s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((3 : ℝ) / 16) with s42 | s42
        · exact s5_l254 d₁ d₂ d₃ s20 s40 s31 s41 s32 s42
        · exact s5_l255 d₁ d₂ d₃ s20 s40 s31 s41 s42 s22
        · exact s5_l256 d₁ d₂ d₃ s20 s40 s41 s21 s32 s42
        · exact s5_l257 d₁ d₂ d₃ s20 s40 s41 s21 s42 s22
        · exact s5_l258 d₁ d₂ d₃ s40 s30 s31 s41 s32 s42
        · exact s5_l259 d₁ d₂ d₃ s40 s30 s31 s41 s42 s22
        · exact s5_l260 d₁ d₂ d₃ s40 s30 s41 s21 s32 s42
        · exact s5_l261 d₁ d₂ d₃ s40 s30 s41 s21 s42 s22
      · exact s5_l262 d₁ d₂ d₃ s30 h0u h1l s31 h2l s32 hγ₁
      · exact s5_l263 d₁ d₂ d₃ s30 h0u h1l s31 s32 s22 hγ₁
      · exact s5_l264 d₁ d₂ d₃ s30 h0u s31 s21 h2l s32
      · exact s5_l265 d₁ d₂ d₃ s30 h0u s31 s21 s32 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((5 : ℝ) / 16) with s42 | s42
        · exact s5_l266 d₁ d₂ d₃ s20 s40 h1l s41 s22 s42
        · exact s5_l267 d₁ d₂ d₃ s20 s40 h1l s41 s42 s32
        · exact s5_l268 d₁ d₂ d₃ s20 s40 s41 s31 s22 s42
        · exact s5_l269 d₁ d₂ d₃ s20 s40 s41 s31 s42 s32
        · exact s5_l270 d₁ d₂ d₃ s40 s30 h1l s41 s22 s42 hγ₁
        · exact s5_l271 d₁ d₂ d₃ s40 s30 h1l s41 s42 s32 hγ₁
        · exact s5_l272 d₁ d₂ d₃ s40 s30 s41 s31 s22 s42
        · exact s5_l273 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · exact s5_l274 d₁ d₂ d₃ s20 s30 h1l s31 s32 s12
      · exact s5_l275 d₁ d₂ d₃ s20 s30 s31 s21 s22 s32
      · exact s5_l276 d₁ d₂ d₃ s20 s30 s31 s21 s32 s12
      · exact s5_l277 d₁ d₂ d₃ s30 h0u h1l s31 s22 s32 hγ₁
      · exact s5_l278 d₁ d₂ d₃ s30 h0u h1l s31 s32 s12 hγ₁
      · exact s5_l279 d₁ d₂ d₃ s30 h0u s31 s21 s22 s32
      · exact s5_l280 d₁ d₂ d₃ s30 h0u s31 s21 s32 s12
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s5_l281 d₁ d₂ d₃ s20 s30 s21 s31 h2l s32
      · exact s5_l282 d₁ d₂ d₃ s20 s30 s21 s31 s32 s22
      · exact s5_l283 d₁ d₂ d₃ s20 s30 s31 s11 h2l s32
      · exact s5_l284 d₁ d₂ d₃ s20 s30 s31 s11 s32 s22
      · exact s5_l285 d₁ d₂ d₃ s30 h0u s21 s31 h2l s32
      · exact s5_l286 d₁ d₂ d₃ s30 h0u s21 s31 s32 s22
      · exact s5_l287 d₁ d₂ d₃ s30 h0u s31 s11 h2l s32
      · exact s5_l288 d₁ d₂ d₃ s30 h0u s31 s11 s32 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · exact s5_l289 d₁ d₂ d₃ s20 s30 s21 s31 s22 s32
      · exact s5_l290 d₁ d₂ d₃ s20 s30 s21 s31 s32 s12
      · exact s5_l291 d₁ d₂ d₃ s20 s30 s31 s11 s22 s32
      · exact s5_l292 d₁ d₂ d₃ s20 s30 s31 s11 s32 s12
      · exact s5_l293 d₁ d₂ d₃ s30 h0u s21 s31 s22 s32
      · exact s5_l294 d₁ d₂ d₃ s30 h0u s21 s31 s32 s12
      · exact s5_l295 d₁ d₂ d₃ s30 h0u s31 s11 s22 s32
      · exact s5_l296 d₁ d₂ d₃ s30 h0u s31 s11 s32 s12
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((5 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((9 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((9 : ℝ) / 16) with s42 | s42
        · rcases le_total d₁ ((17 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((1 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((17 : ℝ) / 32) with s52 | s52
          · exact s5_l297 d₁ d₂ d₃ s10 s50 h1l s51 s12 s52
          · rcases le_total d₁ ((33 : ℝ) / 64) with s60 | s60 <;> rcases le_total d₂ ((1 : ℝ) / 64) with s61 | s61 <;> rcases le_total d₃ ((35 : ℝ) / 64) with s62 | s62
            · exact s5_l298 d₁ d₂ d₃ s10 s60 h1l s61 s52 s62
            · exact s5_l299 d₁ d₂ d₃ s10 s60 h1l s61 s62 s42
            · exact s5_l300 d₁ d₂ d₃ s10 s60 s61 s51 s52 s62
            · exact s5_l301 d₁ d₂ d₃ s10 s60 s61 s51 s62 s42
            · exact s5_l302 d₁ d₂ d₃ s60 s50 h1l s61 s52 s62
            · exact s5_l303 d₁ d₂ d₃ s60 s50 h1l s61 s62 s42
            · exact s5_l304 d₁ d₂ d₃ s60 s50 s61 s51 s52 s62
            · exact s5_l305 d₁ d₂ d₃ s60 s50 s61 s51 s62 s42
          · exact s5_l306 d₁ d₂ d₃ s10 s50 s51 s41 s12 s52
          · exact s5_l307 d₁ d₂ d₃ s10 s50 s51 s41 s52 s42
          · exact s5_l308 d₁ d₂ d₃ s50 s40 h1l s51 s12 s52
          · exact s5_l309 d₁ d₂ d₃ s50 s40 h1l s51 s52 s42
          · exact s5_l310 d₁ d₂ d₃ s50 s40 s51 s41 s12 s52
          · exact s5_l311 d₁ d₂ d₃ s50 s40 s51 s41 s52 s42
        · rcases le_total d₁ ((17 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((1 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((19 : ℝ) / 32) with s52 | s52
          · exact s5_l312 d₁ d₂ d₃ s10 s50 h1l s51 s42 s52
          · exact s5_l313 d₁ d₂ d₃ s10 s50 h1l s51 s52 s32
          · exact s5_l314 d₁ d₂ d₃ s10 s50 s51 s41 s42 s52
          · exact s5_l315 d₁ d₂ d₃ s10 s50 s51 s41 s52 s32
          · exact s5_l316 d₁ d₂ d₃ s50 s40 h1l s51 s42 s52
          · exact s5_l317 d₁ d₂ d₃ s50 s40 h1l s51 s52 s32
          · exact s5_l318 d₁ d₂ d₃ s50 s40 s51 s41 s42 s52
          · exact s5_l319 d₁ d₂ d₃ s50 s40 s51 s41 s52 s32
        · exact s5_l320 d₁ d₂ d₃ s10 s40 s41 s31 s12 s42
        · exact s5_l321 d₁ d₂ d₃ s10 s40 s41 s31 s42 s32
        · exact s5_l322 d₁ d₂ d₃ s40 s30 h1l s41 s12 s42
        · exact s5_l323 d₁ d₂ d₃ s40 s30 h1l s41 s42 s32
        · exact s5_l324 d₁ d₂ d₃ s40 s30 s41 s31 s12 s42
        · exact s5_l325 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · rcases le_total d₁ ((9 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((11 : ℝ) / 16) with s42 | s42
        · exact s5_l326 d₁ d₂ d₃ s10 s40 h1l s41 s32 s42
        · exact s5_l327 d₁ d₂ d₃ s10 s40 h1l s41 s42 s22
        · exact s5_l328 d₁ d₂ d₃ s10 s40 s41 s31 s32 s42
        · exact s5_l329 d₁ d₂ d₃ s10 s40 s41 s31 s42 s22
        · exact s5_l330 d₁ d₂ d₃ s40 s30 h1l s41 s32 s42
        · exact s5_l331 d₁ d₂ d₃ s40 s30 h1l s41 s42 s22
        · rcases le_total d₁ ((19 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((3 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((21 : ℝ) / 32) with s52 | s52
          · exact s5_l332 d₁ d₂ d₃ s40 s50 s41 s51 s32 s52
          · exact s5_l333 d₁ d₂ d₃ s40 s50 s41 s51 s52 s42
          · exact s5_l334 d₁ d₂ d₃ s40 s50 s51 s31 s32 s52
          · exact s5_l335 d₁ d₂ d₃ s40 s50 s51 s31 s52 s42
          · exact s5_l336 d₁ d₂ d₃ s50 s30 s41 s51 s32 s52
          · exact s5_l337 d₁ d₂ d₃ s50 s30 s41 s51 s52 s42
          · exact s5_l338 d₁ d₂ d₃ s50 s30 s51 s31 s32 s52
          · exact s5_l339 d₁ d₂ d₃ s50 s30 s51 s31 s52 s42
        · exact s5_l340 d₁ d₂ d₃ s40 s30 s41 s31 s42 s22
      · exact s5_l341 d₁ d₂ d₃ s10 s30 s31 s21 s12 s32
      · exact s5_l342 d₁ d₂ d₃ s10 s30 s31 s21 s32 s22
      · exact s5_l343 d₁ d₂ d₃ s30 s20 h1l s31 s12 s32
      · exact s5_l344 d₁ d₂ d₃ s30 s20 h1l s31 s32 s22
      · exact s5_l345 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s5_l346 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · rcases le_total d₁ ((5 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s5_l347 d₁ d₂ d₃ s10 s30 h1l s31 s22 s32
      · exact s5_l348 d₁ d₂ d₃ s10 s30 h1l s31 s32 h2u
      · exact s5_l349 d₁ d₂ d₃ s10 s30 s31 s21 s22 s32
      · exact s5_l350 d₁ d₂ d₃ s10 s30 s31 s21 s32 h2u
      · exact s5_l351 d₁ d₂ d₃ s30 s20 h1l s31 s22 s32
      · exact s5_l352 d₁ d₂ d₃ s30 s20 h1l s31 s32 h2u
      · rcases le_total d₁ ((11 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((13 : ℝ) / 16) with s42 | s42
        · exact s5_l353 d₁ d₂ d₃ s30 s40 s31 s41 s22 s42
        · exact s5_l354 d₁ d₂ d₃ s30 s40 s31 s41 s42 s32
        · exact s5_l355 d₁ d₂ d₃ s30 s40 s41 s21 s22 s42
        · exact s5_l356 d₁ d₂ d₃ s30 s40 s41 s21 s42 s32
        · exact s5_l357 d₁ d₂ d₃ s40 s20 s31 s41 s22 s42
        · exact s5_l358 d₁ d₂ d₃ s40 s20 s31 s41 s42 s32
        · exact s5_l359 d₁ d₂ d₃ s40 s20 s41 s21 s22 s42
        · exact s5_l360 d₁ d₂ d₃ s40 s20 s41 s21 s42 s32
      · rcases le_total d₁ ((11 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((15 : ℝ) / 16) with s42 | s42
        · exact s5_l361 d₁ d₂ d₃ s30 s40 s31 s41 s32 s42
        · exact s5_l362 d₁ d₂ d₃ s30 s40 s31 s41 s42 h2u
        · exact s5_l363 d₁ d₂ d₃ s30 s40 s41 s21 s32 s42
        · exact s5_l364 d₁ d₂ d₃ s30 s40 s41 s21 s42 h2u
        · exact s5_l365 d₁ d₂ d₃ s40 s20 s31 s41 s32 s42
        · exact s5_l366 d₁ d₂ d₃ s40 s20 s31 s41 s42 h2u
        · exact s5_l367 d₁ d₂ d₃ s40 s20 s41 s21 s32 s42
        · exact s5_l368 d₁ d₂ d₃ s40 s20 s41 s21 s42 h2u
    · exact s5_l369 d₁ d₂ d₃ s10 s20 s21 s11 s12 s22
    · exact s5_l370 d₁ d₂ d₃ s10 s20 s21 s11 s22 h2u
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s5_l371 d₁ d₂ d₃ s20 s30 h1l s31 s12 s32
      · exact s5_l372 d₁ d₂ d₃ s20 s30 h1l s31 s32 s22
      · exact s5_l373 d₁ d₂ d₃ s20 s30 s31 s21 s12 s32
      · exact s5_l374 d₁ d₂ d₃ s20 s30 s31 s21 s32 s22
      · exact s5_l375 d₁ d₂ d₃ s30 h0u h1l s31 s12 s32 hγ₁
      · exact s5_l376 d₁ d₂ d₃ s30 h0u h1l s31 s32 s22 hγ₁
      · exact s5_l377 d₁ d₂ d₃ s30 h0u s31 s21 s12 s32
      · exact s5_l378 d₁ d₂ d₃ s30 h0u s31 s21 s32 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((13 : ℝ) / 16) with s42 | s42
        · exact s5_l379 d₁ d₂ d₃ s20 s40 h1l s41 s22 s42
        · exact s5_l380 d₁ d₂ d₃ s20 s40 h1l s41 s42 s32
        · exact s5_l381 d₁ d₂ d₃ s20 s40 s41 s31 s22 s42
        · rcases le_total d₁ ((25 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((3 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((27 : ℝ) / 32) with s52 | s52
          · exact s5_l382 d₁ d₂ d₃ s20 s50 s41 s51 s42 s52
          · exact s5_l383 d₁ d₂ d₃ s20 s50 s41 s51 s52 s32
          · exact s5_l384 d₁ d₂ d₃ s20 s50 s51 s31 s42 s52
          · exact s5_l385 d₁ d₂ d₃ s20 s50 s51 s31 s52 s32
          · exact s5_l386 d₁ d₂ d₃ s50 s40 s41 s51 s42 s52
          · exact s5_l387 d₁ d₂ d₃ s50 s40 s41 s51 s52 s32
          · exact s5_l388 d₁ d₂ d₃ s50 s40 s51 s31 s42 s52
          · exact s5_l389 d₁ d₂ d₃ s50 s40 s51 s31 s52 s32
        · exact s5_l390 d₁ d₂ d₃ s40 s30 h1l s41 s22 s42 hγ₁
        · exact s5_l391 d₁ d₂ d₃ s40 s30 h1l s41 s42 s32 hγ₁
        · exact s5_l392 d₁ d₂ d₃ s40 s30 s41 s31 s22 s42
        · exact s5_l393 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((15 : ℝ) / 16) with s42 | s42
        · exact s5_l394 d₁ d₂ d₃ s20 s40 h1l s41 s32 s42
        · exact s5_l395 d₁ d₂ d₃ s20 s40 h1l s41 s42 h2u
        · exact s5_l396 d₁ d₂ d₃ s20 s40 s41 s31 s32 s42
        · exact s5_l397 d₁ d₂ d₃ s20 s40 s41 s31 s42 h2u
        · exact s5_l398 d₁ d₂ d₃ s40 s30 h1l s41 s32 s42 hγ₁
        · exact s5_l399 d₁ d₂ d₃ s40 s30 h1l s41 s42 h2u hγ₁
        · exact s5_l400 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s5_l401 d₁ d₂ d₃ s40 s30 s41 s31 s42 h2u
      · exact s5_l402 d₁ d₂ d₃ s20 s30 s31 s21 s22 s32
      · exact s5_l403 d₁ d₂ d₃ s20 s30 s31 s21 s32 h2u
      · exact s5_l404 d₁ d₂ d₃ s30 h0u h1l s31 s22 s32 hγ₁
      · exact s5_l405 d₁ d₂ d₃ s30 h0u h1l s31 s32 h2u hγ₁
      · exact s5_l406 d₁ d₂ d₃ s30 h0u s31 s21 s22 s32
      · exact s5_l407 d₁ d₂ d₃ s30 h0u s31 s21 s32 h2u
    · exact s5_l408 d₁ d₂ d₃ s20 h0u s21 s11 s12 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s5_l409 d₁ d₂ d₃ s20 s30 s21 s31 s22 s32
      · exact s5_l410 d₁ d₂ d₃ s20 s30 s21 s31 s32 h2u
      · exact s5_l411 d₁ d₂ d₃ s20 s30 s31 s11 s22 s32
      · exact s5_l412 d₁ d₂ d₃ s20 s30 s31 s11 s32 h2u
      · exact s5_l413 d₁ d₂ d₃ s30 h0u s21 s31 s22 s32
      · exact s5_l414 d₁ d₂ d₃ s30 h0u s21 s31 s32 h2u
      · exact s5_l415 d₁ d₂ d₃ s30 h0u s31 s11 s22 s32
      · exact s5_l416 d₁ d₂ d₃ s30 h0u s31 s11 s32 h2u
  · exact s5_l417 d₁ d₂ d₃ s10 h0u s11 h1u h2l s12
  · exact s5_l418 d₁ d₂ d₃ s10 h0u s11 h1u s12 h2u

theorem subject6 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 6 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · exact s6_l419 d₁ d₂ d₃ h0l s10 h1l s11 h2l s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s6_l420 d₁ d₂ d₃ h0l s30 h1l s31 s12 s32
      · exact s6_l421 d₁ d₂ d₃ h0l s30 h1l s31 s32 s22
      · exact s6_l422 d₁ d₂ d₃ h0l s30 s31 s21 s12 s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((11 : ℝ) / 16) with s42 | s42
        · exact s6_l423 d₁ d₂ d₃ h0l s40 s31 s41 s32 s42
        · exact s6_l424 d₁ d₂ d₃ h0l s40 s31 s41 s42 s22
        · exact s6_l425 d₁ d₂ d₃ h0l s40 s41 s21 s32 s42
        · exact s6_l426 d₁ d₂ d₃ h0l s40 s41 s21 s42 s22
        · exact s6_l427 d₁ d₂ d₃ s40 s30 s31 s41 s32 s42
        · exact s6_l428 d₁ d₂ d₃ s40 s30 s31 s41 s42 s22
        · exact s6_l429 d₁ d₂ d₃ s40 s30 s41 s21 s32 s42
        · exact s6_l430 d₁ d₂ d₃ s40 s30 s41 s21 s42 s22
      · exact s6_l431 d₁ d₂ d₃ s30 s20 h1l s31 s12 s32
      · exact s6_l432 d₁ d₂ d₃ s30 s20 h1l s31 s32 s22
      · exact s6_l433 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s6_l434 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s6_l435 d₁ d₂ d₃ h0l s30 h1l s31 s22 s32
      · exact s6_l436 d₁ d₂ d₃ h0l s30 h1l s31 s32 h2u
      · exact s6_l437 d₁ d₂ d₃ h0l s30 s31 s21 s22 s32
      · exact s6_l438 d₁ d₂ d₃ h0l s30 s31 s21 s32 h2u
      · exact s6_l439 d₁ d₂ d₃ s30 s20 h1l s31 s22 s32
      · exact s6_l440 d₁ d₂ d₃ s30 s20 h1l s31 s32 h2u
      · exact s6_l441 d₁ d₂ d₃ s30 s20 s31 s21 s22 s32
      · exact s6_l442 d₁ d₂ d₃ s30 s20 s31 s21 s32 h2u
    · exact s6_l443 d₁ d₂ d₃ h0l s20 s21 s11 s12 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s6_l444 d₁ d₂ d₃ h0l s30 s21 s31 s22 s32
      · exact s6_l445 d₁ d₂ d₃ h0l s30 s21 s31 s32 h2u
      · exact s6_l446 d₁ d₂ d₃ h0l s30 s31 s11 s22 s32
      · exact s6_l447 d₁ d₂ d₃ h0l s30 s31 s11 s32 h2u
      · rcases le_total d₁ ((3 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((5 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((13 : ℝ) / 16) with s42 | s42
        · exact s6_l448 d₁ d₂ d₃ s30 s40 s21 s41 s22 s42
        · exact s6_l449 d₁ d₂ d₃ s30 s40 s21 s41 s42 s32
        · exact s6_l450 d₁ d₂ d₃ s30 s40 s41 s31 s22 s42
        · exact s6_l451 d₁ d₂ d₃ s30 s40 s41 s31 s42 s32
        · exact s6_l452 d₁ d₂ d₃ s40 s20 s21 s41 s22 s42
        · exact s6_l453 d₁ d₂ d₃ s40 s20 s21 s41 s42 s32
        · exact s6_l454 d₁ d₂ d₃ s40 s20 s41 s31 s22 s42
        · exact s6_l455 d₁ d₂ d₃ s40 s20 s41 s31 s42 s32
      · exact s6_l456 d₁ d₂ d₃ s30 s20 s21 s31 s32 h2u
      · exact s6_l457 d₁ d₂ d₃ s30 s20 s31 s11 s22 s32
      · exact s6_l458 d₁ d₂ d₃ s30 s20 s31 s11 s32 h2u
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s6_l459 d₁ d₂ d₃ s20 s30 h1l s31 s12 s32
      · exact s6_l460 d₁ d₂ d₃ s20 s30 h1l s31 s32 s22
      · exact s6_l461 d₁ d₂ d₃ s20 s30 s31 s21 s12 s32
      · exact s6_l462 d₁ d₂ d₃ s20 s30 s31 s21 s32 s22
      · exact s6_l463 d₁ d₂ d₃ s30 s10 h1l s31 s12 s32
      · exact s6_l464 d₁ d₂ d₃ s30 s10 h1l s31 s32 s22
      · exact s6_l465 d₁ d₂ d₃ s30 s10 s31 s21 s12 s32
      · exact s6_l466 d₁ d₂ d₃ s30 s10 s31 s21 s32 s22
    · exact s6_l467 d₁ d₂ d₃ s20 s10 h1l s21 s22 h2u
    · exact s6_l468 d₁ d₂ d₃ s20 s10 s21 s11 s12 s22
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s6_l469 d₁ d₂ d₃ s20 s30 s21 s31 s22 s32
      · exact s6_l470 d₁ d₂ d₃ s20 s30 s21 s31 s32 h2u
      · exact s6_l471 d₁ d₂ d₃ s20 s30 s31 s11 s22 s32
      · exact s6_l472 d₁ d₂ d₃ s20 s30 s31 s11 s32 h2u
      · exact s6_l473 d₁ d₂ d₃ s30 s10 s21 s31 s22 s32
      · exact s6_l474 d₁ d₂ d₃ s30 s10 s21 s31 s32 h2u
      · exact s6_l475 d₁ d₂ d₃ s30 s10 s31 s11 s22 s32
      · exact s6_l476 d₁ d₂ d₃ s30 s10 s31 s11 s32 h2u
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s6_l477 d₁ d₂ d₃ h0l s20 s11 s21 h2l s22
    · exact s6_l478 d₁ d₂ d₃ h0l s20 s11 s21 s22 s12
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l479 d₁ d₂ d₃ h0l s30 s21 s31 h2l s32
      · exact s6_l480 d₁ d₂ d₃ h0l s30 s21 s31 s32 s22
      · exact s6_l481 d₁ d₂ d₃ h0l s30 s31 h1u h2l s32 hγ₂
      · exact s6_l482 d₁ d₂ d₃ h0l s30 s31 h1u s32 s22
      · exact s6_l483 d₁ d₂ d₃ s30 s20 s21 s31 h2l s32
      · exact s6_l484 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s6_l485 d₁ d₂ d₃ s30 s20 s31 h1u h2l s32 hγ₂
      · exact s6_l486 d₁ d₂ d₃ s30 s20 s31 h1u s32 s22
    · exact s6_l487 d₁ d₂ d₃ h0l s20 s21 h1u s22 s12
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l488 d₁ d₂ d₃ s20 s30 s11 s31 h2l s32
      · rcases le_total d₁ ((5 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((9 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((3 : ℝ) / 16) with s42 | s42
        · exact s6_l489 d₁ d₂ d₃ s20 s40 s11 s41 s32 s42
        · exact s6_l490 d₁ d₂ d₃ s20 s40 s11 s41 s42 s22
        · exact s6_l491 d₁ d₂ d₃ s20 s40 s41 s31 s32 s42
        · exact s6_l492 d₁ d₂ d₃ s20 s40 s41 s31 s42 s22
        · exact s6_l493 d₁ d₂ d₃ s40 s30 s11 s41 s32 s42
        · exact s6_l494 d₁ d₂ d₃ s40 s30 s11 s41 s42 s22
        · exact s6_l495 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s6_l496 d₁ d₂ d₃ s40 s30 s41 s31 s42 s22
      · exact s6_l497 d₁ d₂ d₃ s20 s30 s31 s21 h2l s32
      · exact s6_l498 d₁ d₂ d₃ s20 s30 s31 s21 s32 s22
      · exact s6_l499 d₁ d₂ d₃ s30 s10 s11 s31 h2l s32
      · exact s6_l500 d₁ d₂ d₃ s30 s10 s11 s31 s32 s22
      · exact s6_l501 d₁ d₂ d₃ s30 s10 s31 s21 h2l s32
      · exact s6_l502 d₁ d₂ d₃ s30 s10 s31 s21 s32 s22
    · exact s6_l503 d₁ d₂ d₃ s20 s10 s11 s21 s22 s12
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l504 d₁ d₂ d₃ s20 s30 s21 s31 h2l s32
      · exact s6_l505 d₁ d₂ d₃ s20 s30 s21 s31 s32 s22
      · exact s6_l506 d₁ d₂ d₃ s20 s30 s31 h1u h2l s32 hγ₂
      · exact s6_l507 d₁ d₂ d₃ s20 s30 s31 h1u s32 s22
      · exact s6_l508 d₁ d₂ d₃ s30 s10 s21 s31 h2l s32
      · exact s6_l509 d₁ d₂ d₃ s30 s10 s21 s31 s32 s22
      · exact s6_l510 d₁ d₂ d₃ s30 s10 s31 h1u h2l s32 hγ₂
      · exact s6_l511 d₁ d₂ d₃ s30 s10 s31 h1u s32 s22
    · exact s6_l512 d₁ d₂ d₃ s20 s10 s21 h1u s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s6_l513 d₁ d₂ d₃ h0l s20 s11 s21 s12 s22
    · exact s6_l514 d₁ d₂ d₃ h0l s20 s11 s21 s22 h2u
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s6_l515 d₁ d₂ d₃ h0l s30 s21 s31 s12 s32
      · exact s6_l516 d₁ d₂ d₃ h0l s30 s21 s31 s32 s22
      · exact s6_l517 d₁ d₂ d₃ h0l s30 s31 h1u s12 s32
      · exact s6_l518 d₁ d₂ d₃ h0l s30 s31 h1u s32 s22
      · exact s6_l519 d₁ d₂ d₃ s30 s20 s21 s31 s12 s32
      · exact s6_l520 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s6_l521 d₁ d₂ d₃ s30 s20 s31 h1u s12 s32
      · exact s6_l522 d₁ d₂ d₃ s30 s20 s31 h1u s32 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s6_l523 d₁ d₂ d₃ h0l s30 s21 s31 s22 s32
      · exact s6_l524 d₁ d₂ d₃ h0l s30 s21 s31 s32 h2u
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((15 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((13 : ℝ) / 16) with s42 | s42
        · exact s6_l525 d₁ d₂ d₃ h0l s40 s31 s41 s22 s42
        · exact s6_l526 d₁ d₂ d₃ h0l s40 s31 s41 s42 s32
        · exact s6_l527 d₁ d₂ d₃ h0l s40 s41 h1u s22 s42
        · exact s6_l528 d₁ d₂ d₃ h0l s40 s41 h1u s42 s32
        · exact s6_l529 d₁ d₂ d₃ s40 s30 s31 s41 s22 s42
        · exact s6_l530 d₁ d₂ d₃ s40 s30 s31 s41 s42 s32
        · exact s6_l531 d₁ d₂ d₃ s40 s30 s41 h1u s22 s42
        · exact s6_l532 d₁ d₂ d₃ s40 s30 s41 h1u s42 s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((15 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((15 : ℝ) / 16) with s42 | s42
        · exact s6_l533 d₁ d₂ d₃ h0l s40 s31 s41 s32 s42
        · exact s6_l534 d₁ d₂ d₃ h0l s40 s31 s41 s42 h2u
        · rcases le_total d₁ ((1 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((31 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((29 : ℝ) / 32) with s52 | s52
          · exact s6_l535 d₁ d₂ d₃ h0l s50 s41 s51 s32 s52
          · exact s6_l536 d₁ d₂ d₃ h0l s50 s41 s51 s52 s42
          · exact s6_l537 d₁ d₂ d₃ h0l s50 s51 h1u s32 s52
          · exact s6_l538 d₁ d₂ d₃ h0l s50 s51 h1u s52 s42
          · exact s6_l539 d₁ d₂ d₃ s50 s40 s41 s51 s32 s52
          · exact s6_l540 d₁ d₂ d₃ s50 s40 s41 s51 s52 s42
          · exact s6_l541 d₁ d₂ d₃ s50 s40 s51 h1u s32 s52
          · exact s6_l542 d₁ d₂ d₃ s50 s40 s51 h1u s52 s42
        · rcases le_total d₁ ((1 : ℝ) / 32) with s50 | s50 <;> rcases le_total d₂ ((31 : ℝ) / 32) with s51 | s51 <;> rcases le_total d₃ ((31 : ℝ) / 32) with s52 | s52
          · exact s6_l543 d₁ d₂ d₃ h0l s50 s41 s51 s42 s52
          · exact s6_l544 d₁ d₂ d₃ h0l s50 s41 s51 s52 h2u
          · exact s6_l545 d₁ d₂ d₃ h0l s50 s51 h1u s42 s52
          · exact s6_l546 d₁ d₂ d₃ h0l s50 s51 h1u s52 h2u
          · exact s6_l547 d₁ d₂ d₃ s50 s40 s41 s51 s42 s52
          · exact s6_l548 d₁ d₂ d₃ s50 s40 s41 s51 s52 h2u
          · exact s6_l549 d₁ d₂ d₃ s50 s40 s51 h1u s42 s52
          · exact s6_l550 d₁ d₂ d₃ s50 s40 s51 h1u s52 h2u
        · exact s6_l551 d₁ d₂ d₃ s40 s30 s31 s41 s32 s42
        · exact s6_l552 d₁ d₂ d₃ s40 s30 s31 s41 s42 h2u
        · exact s6_l553 d₁ d₂ d₃ s40 s30 s41 h1u s32 s42
        · exact s6_l554 d₁ d₂ d₃ s40 s30 s41 h1u s42 h2u
      · exact s6_l555 d₁ d₂ d₃ s30 s20 s21 s31 s22 s32
      · exact s6_l556 d₁ d₂ d₃ s30 s20 s21 s31 s32 h2u
      · exact s6_l557 d₁ d₂ d₃ s30 s20 s31 h1u s22 s32
      · exact s6_l558 d₁ d₂ d₃ s30 s20 s31 h1u s32 h2u
    · exact s6_l559 d₁ d₂ d₃ s20 s10 s11 s21 s12 s22
    · exact s6_l560 d₁ d₂ d₃ s20 s10 s11 s21 s22 h2u
    · exact s6_l561 d₁ d₂ d₃ s20 s10 s21 h1u s12 s22
    · exact s6_l562 d₁ d₂ d₃ s20 s10 s21 h1u s22 h2u
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s6_l563 d₁ d₂ d₃ s10 s20 h1l s21 h2l s22
    · exact s6_l564 d₁ d₂ d₃ s10 s20 h1l s21 s22 s12
    · exact s6_l565 d₁ d₂ d₃ s10 s20 s21 s11 h2l s22
    · exact s6_l566 d₁ d₂ d₃ s10 s20 s21 s11 s22 s12
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l567 d₁ d₂ d₃ s20 s30 h1l s31 h2l s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((3 : ℝ) / 16) with s42 | s42
        · exact s6_l568 d₁ d₂ d₃ s20 s40 h1l s41 s32 s42
        · exact s6_l569 d₁ d₂ d₃ s20 s40 h1l s41 s42 s22
        · exact s6_l570 d₁ d₂ d₃ s20 s40 s41 s31 s32 s42
        · exact s6_l571 d₁ d₂ d₃ s20 s40 s41 s31 s42 s22
        · exact s6_l572 d₁ d₂ d₃ s40 s30 h1l s41 s32 s42 hγ₁
        · exact s6_l573 d₁ d₂ d₃ s40 s30 h1l s41 s42 s22 hγ₁
        · exact s6_l574 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s6_l575 d₁ d₂ d₃ s40 s30 s41 s31 s42 s22
      · exact s6_l576 d₁ d₂ d₃ s20 s30 s31 s21 h2l s32
      · exact s6_l577 d₁ d₂ d₃ s20 s30 s31 s21 s32 s22
      · exact s6_l578 d₁ d₂ d₃ s30 h0u h1l s31 h2l s32 hγ₁
      · exact s6_l579 d₁ d₂ d₃ s30 h0u h1l s31 s32 s22 hγ₁
      · rcases le_total d₁ ((15 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((3 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((1 : ℝ) / 16) with s42 | s42
        · exact s6_l580 d₁ d₂ d₃ s30 s40 s31 s41 h2l s42
        · exact s6_l581 d₁ d₂ d₃ s30 s40 s31 s41 s42 s32
        · exact s6_l582 d₁ d₂ d₃ s30 s40 s41 s21 h2l s42
        · exact s6_l583 d₁ d₂ d₃ s30 s40 s41 s21 s42 s32
        · exact s6_l584 d₁ d₂ d₃ s40 h0u s31 s41 h2l s42 hγ₁
        · exact s6_l585 d₁ d₂ d₃ s40 h0u s31 s41 s42 s32 hγ₁
        · exact s6_l586 d₁ d₂ d₃ s40 h0u s41 s21 h2l s42
        · exact s6_l587 d₁ d₂ d₃ s40 h0u s41 s21 s42 s32
      · exact s6_l588 d₁ d₂ d₃ s30 h0u s31 s21 s32 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · exact s6_l589 d₁ d₂ d₃ s20 s30 h1l s31 s22 s32
      · exact s6_l590 d₁ d₂ d₃ s20 s30 h1l s31 s32 s12
      · exact s6_l591 d₁ d₂ d₃ s20 s30 s31 s21 s22 s32
      · exact s6_l592 d₁ d₂ d₃ s20 s30 s31 s21 s32 s12
      · exact s6_l593 d₁ d₂ d₃ s30 h0u h1l s31 s22 s32 hγ₁
      · exact s6_l594 d₁ d₂ d₃ s30 h0u h1l s31 s32 s12 hγ₁
      · exact s6_l595 d₁ d₂ d₃ s30 h0u s31 s21 s22 s32
      · exact s6_l596 d₁ d₂ d₃ s30 h0u s31 s21 s32 s12
    · exact s6_l597 d₁ d₂ d₃ s20 h0u s21 s11 h2l s22
    · exact s6_l598 d₁ d₂ d₃ s20 h0u s21 s11 s22 s12
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((5 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s6_l599 d₁ d₂ d₃ s10 s30 h1l s31 s12 s32
      · exact s6_l600 d₁ d₂ d₃ s10 s30 h1l s31 s32 s22
      · exact s6_l601 d₁ d₂ d₃ s10 s30 s31 s21 s12 s32
      · exact s6_l602 d₁ d₂ d₃ s10 s30 s31 s21 s32 s22
      · exact s6_l603 d₁ d₂ d₃ s30 s20 h1l s31 s12 s32
      · exact s6_l604 d₁ d₂ d₃ s30 s20 h1l s31 s32 s22
      · exact s6_l605 d₁ d₂ d₃ s30 s20 s31 s21 s12 s32
      · exact s6_l606 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · exact s6_l607 d₁ d₂ d₃ s10 s20 h1l s21 s22 h2u
    · exact s6_l608 d₁ d₂ d₃ s10 s20 s21 s11 s12 s22
    · exact s6_l609 d₁ d₂ d₃ s10 s20 s21 s11 s22 h2u
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s6_l610 d₁ d₂ d₃ s20 s30 h1l s31 s12 s32
      · exact s6_l611 d₁ d₂ d₃ s20 s30 h1l s31 s32 s22
      · exact s6_l612 d₁ d₂ d₃ s20 s30 s31 s21 s12 s32
      · exact s6_l613 d₁ d₂ d₃ s20 s30 s31 s21 s32 s22
      · exact s6_l614 d₁ d₂ d₃ s30 h0u h1l s31 s12 s32 hγ₁
      · exact s6_l615 d₁ d₂ d₃ s30 h0u h1l s31 s32 s22 hγ₁
      · exact s6_l616 d₁ d₂ d₃ s30 h0u s31 s21 s12 s32
      · exact s6_l617 d₁ d₂ d₃ s30 h0u s31 s21 s32 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((1 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((1 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((13 : ℝ) / 16) with s42 | s42
        · exact s6_l618 d₁ d₂ d₃ s20 s40 h1l s41 s22 s42
        · exact s6_l619 d₁ d₂ d₃ s20 s40 h1l s41 s42 s32
        · exact s6_l620 d₁ d₂ d₃ s20 s40 s41 s31 s22 s42
        · exact s6_l621 d₁ d₂ d₃ s20 s40 s41 s31 s42 s32
        · exact s6_l622 d₁ d₂ d₃ s40 s30 h1l s41 s22 s42 hγ₁
        · exact s6_l623 d₁ d₂ d₃ s40 s30 h1l s41 s42 s32 hγ₁
        · exact s6_l624 d₁ d₂ d₃ s40 s30 s41 s31 s22 s42
        · exact s6_l625 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · exact s6_l626 d₁ d₂ d₃ s20 s30 h1l s31 s32 h2u
      · exact s6_l627 d₁ d₂ d₃ s20 s30 s31 s21 s22 s32
      · exact s6_l628 d₁ d₂ d₃ s20 s30 s31 s21 s32 h2u
      · exact s6_l629 d₁ d₂ d₃ s30 h0u h1l s31 s22 s32 hγ₁
      · exact s6_l630 d₁ d₂ d₃ s30 h0u h1l s31 s32 h2u hγ₁
      · exact s6_l631 d₁ d₂ d₃ s30 h0u s31 s21 s22 s32
      · exact s6_l632 d₁ d₂ d₃ s30 h0u s31 s21 s32 h2u
    · exact s6_l633 d₁ d₂ d₃ s20 h0u s21 s11 s12 s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((7 : ℝ) / 8) with s32 | s32
      · exact s6_l634 d₁ d₂ d₃ s20 s30 s21 s31 s22 s32
      · rcases le_total d₁ ((13 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((5 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((15 : ℝ) / 16) with s42 | s42
        · exact s6_l635 d₁ d₂ d₃ s20 s40 s21 s41 s32 s42
        · exact s6_l636 d₁ d₂ d₃ s20 s40 s21 s41 s42 h2u
        · exact s6_l637 d₁ d₂ d₃ s20 s40 s41 s31 s32 s42
        · exact s6_l638 d₁ d₂ d₃ s20 s40 s41 s31 s42 h2u
        · exact s6_l639 d₁ d₂ d₃ s40 s30 s21 s41 s32 s42
        · exact s6_l640 d₁ d₂ d₃ s40 s30 s21 s41 s42 h2u
        · exact s6_l641 d₁ d₂ d₃ s40 s30 s41 s31 s32 s42
        · exact s6_l642 d₁ d₂ d₃ s40 s30 s41 s31 s42 h2u
      · exact s6_l643 d₁ d₂ d₃ s20 s30 s31 s11 s22 s32
      · exact s6_l644 d₁ d₂ d₃ s20 s30 s31 s11 s32 h2u
      · exact s6_l645 d₁ d₂ d₃ s30 h0u s21 s31 s22 s32
      · exact s6_l646 d₁ d₂ d₃ s30 h0u s21 s31 s32 h2u
      · exact s6_l647 d₁ d₂ d₃ s30 h0u s31 s11 s22 s32
      · exact s6_l648 d₁ d₂ d₃ s30 h0u s31 s11 s32 h2u
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s6_l649 d₁ d₂ d₃ s10 s20 s11 s21 h2l s22
    · exact s6_l650 d₁ d₂ d₃ s10 s20 s11 s21 s22 s12
    · rcases le_total d₁ ((5 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l651 d₁ d₂ d₃ s10 s30 s21 s31 h2l s32
      · exact s6_l652 d₁ d₂ d₃ s10 s30 s21 s31 s32 s22
      · exact s6_l653 d₁ d₂ d₃ s10 s30 s31 h1u h2l s32 hγ₂
      · exact s6_l654 d₁ d₂ d₃ s10 s30 s31 h1u s32 s22
      · exact s6_l655 d₁ d₂ d₃ s30 s20 s21 s31 h2l s32
      · exact s6_l656 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s6_l657 d₁ d₂ d₃ s30 s20 s31 h1u h2l s32 hγ₂
      · exact s6_l658 d₁ d₂ d₃ s30 s20 s31 h1u s32 s22
    · exact s6_l659 d₁ d₂ d₃ s10 s20 s21 h1u s22 s12
    · exact s6_l660 d₁ d₂ d₃ s20 h0u s11 s21 h2l s22
    · exact s6_l661 d₁ d₂ d₃ s20 h0u s11 s21 s22 s12
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s6_l662 d₁ d₂ d₃ s20 s30 s21 s31 h2l s32
      · exact s6_l663 d₁ d₂ d₃ s20 s30 s21 s31 s32 s22
      · exact s6_l664 d₁ d₂ d₃ s20 s30 s31 h1u h2l s32 hγ₂
      · exact s6_l665 d₁ d₂ d₃ s20 s30 s31 h1u s32 s22
      · exact s6_l666 d₁ d₂ d₃ s30 h0u s21 s31 h2l s32
      · exact s6_l667 d₁ d₂ d₃ s30 h0u s21 s31 s32 s22
      · exact s6_l668 d₁ d₂ d₃ s30 h0u s31 h1u h2l s32 hγ₂
      · exact s6_l669 d₁ d₂ d₃ s30 h0u s31 h1u s32 s22
    · exact s6_l670 d₁ d₂ d₃ s20 h0u s21 h1u s22 s12
  · exact s6_l671 d₁ d₂ d₃ s10 h0u s11 h1u s12 h2u

theorem subject7 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : LonelyForSubject (bs83 d₁ d₂ d₃) 7 := by
  rcases le_total d₁ ((1 : ℝ) / 2) with s10 | s10 <;> rcases le_total d₂ ((1 : ℝ) / 2) with s11 | s11 <;> rcases le_total d₃ ((1 : ℝ) / 2) with s12 | s12
  · exact s7_l672 d₁ d₂ d₃ h0l s10 h1l s11 h2l s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((1 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s7_l673 d₁ d₂ d₃ h0l s20 h1l s21 s12 s22
    · exact s7_l674 d₁ d₂ d₃ h0l s20 h1l s21 s22 h2u
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((3 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((5 : ℝ) / 8) with s32 | s32
      · exact s7_l675 d₁ d₂ d₃ h0l s30 s21 s31 s12 s32
      · exact s7_l676 d₁ d₂ d₃ h0l s30 s21 s31 s32 s22
      · exact s7_l677 d₁ d₂ d₃ h0l s30 s31 s11 s12 s32
      · exact s7_l678 d₁ d₂ d₃ h0l s30 s31 s11 s32 s22
      · exact s7_l679 d₁ d₂ d₃ s30 s20 s21 s31 s12 s32
      · exact s7_l680 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s7_l681 d₁ d₂ d₃ s30 s20 s31 s11 s12 s32
      · exact s7_l682 d₁ d₂ d₃ s30 s20 s31 s11 s32 s22
    · exact s7_l683 d₁ d₂ d₃ h0l s20 s21 s11 s22 h2u
    · exact s7_l684 d₁ d₂ d₃ s20 s10 h1l s21 s12 s22
    · exact s7_l685 d₁ d₂ d₃ s20 s10 h1l s21 s22 h2u
    · exact s7_l686 d₁ d₂ d₃ s20 s10 s21 s11 s12 s22
    · exact s7_l687 d₁ d₂ d₃ s20 s10 s21 s11 s22 h2u
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s7_l688 d₁ d₂ d₃ h0l s30 s11 s31 h2l s32
      · exact s7_l689 d₁ d₂ d₃ h0l s30 s11 s31 s32 s22
      · exact s7_l690 d₁ d₂ d₃ h0l s30 s31 s21 h2l s32
      · exact s7_l691 d₁ d₂ d₃ h0l s30 s31 s21 s32 s22
      · exact s7_l692 d₁ d₂ d₃ s30 s20 s11 s31 h2l s32
      · exact s7_l693 d₁ d₂ d₃ s30 s20 s11 s31 s32 s22
      · exact s7_l694 d₁ d₂ d₃ s30 s20 s31 s21 h2l s32
      · exact s7_l695 d₁ d₂ d₃ s30 s20 s31 s21 s32 s22
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · exact s7_l696 d₁ d₂ d₃ h0l s30 s11 s31 s22 s32
      · exact s7_l697 d₁ d₂ d₃ h0l s30 s11 s31 s32 s12
      · exact s7_l698 d₁ d₂ d₃ h0l s30 s31 s21 s22 s32
      · exact s7_l699 d₁ d₂ d₃ h0l s30 s31 s21 s32 s12
      · exact s7_l700 d₁ d₂ d₃ s30 s20 s11 s31 s22 s32
      · exact s7_l701 d₁ d₂ d₃ s30 s20 s11 s31 s32 s12
      · exact s7_l702 d₁ d₂ d₃ s30 s20 s31 s21 s22 s32
      · exact s7_l703 d₁ d₂ d₃ s30 s20 s31 s21 s32 s12
    · rcases le_total d₁ ((1 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · rcases le_total d₁ ((1 : ℝ) / 16) with s40 | s40 <;> rcases le_total d₂ ((13 : ℝ) / 16) with s41 | s41 <;> rcases le_total d₃ ((1 : ℝ) / 16) with s42 | s42
        · exact s7_l704 d₁ d₂ d₃ h0l s40 s21 s41 h2l s42
        · exact s7_l705 d₁ d₂ d₃ h0l s40 s21 s41 s42 s32
        · exact s7_l706 d₁ d₂ d₃ h0l s40 s41 s31 h2l s42 hγ₂
        · exact s7_l707 d₁ d₂ d₃ h0l s40 s41 s31 s42 s32
        · exact s7_l708 d₁ d₂ d₃ s40 s30 s21 s41 h2l s42
        · exact s7_l709 d₁ d₂ d₃ s40 s30 s21 s41 s42 s32
        · exact s7_l710 d₁ d₂ d₃ s40 s30 s41 s31 h2l s42 hγ₂
        · exact s7_l711 d₁ d₂ d₃ s40 s30 s41 s31 s42 s32
      · exact s7_l712 d₁ d₂ d₃ h0l s30 s21 s31 s32 s22
      · exact s7_l713 d₁ d₂ d₃ h0l s30 s31 h1u h2l s32 hγ₂
      · exact s7_l714 d₁ d₂ d₃ h0l s30 s31 h1u s32 s22
      · exact s7_l715 d₁ d₂ d₃ s30 s20 s21 s31 h2l s32
      · exact s7_l716 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s7_l717 d₁ d₂ d₃ s30 s20 s31 h1u h2l s32 hγ₂
      · exact s7_l718 d₁ d₂ d₃ s30 s20 s31 h1u s32 s22
    · exact s7_l719 d₁ d₂ d₃ h0l s20 s21 h1u s22 s12
    · exact s7_l720 d₁ d₂ d₃ s20 s10 s11 s21 h2l s22
    · exact s7_l721 d₁ d₂ d₃ s20 s10 s11 s21 s22 s12
    · rcases le_total d₁ ((3 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s7_l722 d₁ d₂ d₃ s20 s30 s21 s31 h2l s32
      · exact s7_l723 d₁ d₂ d₃ s20 s30 s21 s31 s32 s22
      · exact s7_l724 d₁ d₂ d₃ s20 s30 s31 h1u h2l s32 hγ₂
      · exact s7_l725 d₁ d₂ d₃ s20 s30 s31 h1u s32 s22
      · exact s7_l726 d₁ d₂ d₃ s30 s10 s21 s31 h2l s32
      · exact s7_l727 d₁ d₂ d₃ s30 s10 s21 s31 s32 s22
      · exact s7_l728 d₁ d₂ d₃ s30 s10 s31 h1u h2l s32 hγ₂
      · exact s7_l729 d₁ d₂ d₃ s30 s10 s31 h1u s32 s22
    · exact s7_l730 d₁ d₂ d₃ s20 s10 s21 h1u s22 s12
  · rcases le_total d₁ ((1 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((3 : ℝ) / 4) with s22 | s22
    · exact s7_l731 d₁ d₂ d₃ h0l s20 s11 s21 s12 s22
    · exact s7_l732 d₁ d₂ d₃ h0l s20 s11 s21 s22 h2u
    · exact s7_l733 d₁ d₂ d₃ h0l s20 s21 h1u s12 s22
    · exact s7_l734 d₁ d₂ d₃ h0l s20 s21 h1u s22 h2u
    · exact s7_l735 d₁ d₂ d₃ s20 s10 s11 s21 s12 s22
    · exact s7_l736 d₁ d₂ d₃ s20 s10 s11 s21 s22 h2u
    · exact s7_l737 d₁ d₂ d₃ s20 s10 s21 h1u s12 s22
    · exact s7_l738 d₁ d₂ d₃ s20 s10 s21 h1u s22 h2u
  · exact s7_l739 d₁ d₂ d₃ s10 h0u h1l s11 h2l s12
  · exact s7_l740 d₁ d₂ d₃ s10 h0u h1l s11 s12 h2u
  · rcases le_total d₁ ((3 : ℝ) / 4) with s20 | s20 <;> rcases le_total d₂ ((3 : ℝ) / 4) with s21 | s21 <;> rcases le_total d₃ ((1 : ℝ) / 4) with s22 | s22
    · exact s7_l741 d₁ d₂ d₃ s10 s20 s11 s21 h2l s22
    · exact s7_l742 d₁ d₂ d₃ s10 s20 s11 s21 s22 s12
    · rcases le_total d₁ ((5 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s7_l743 d₁ d₂ d₃ s10 s30 s21 s31 h2l s32
      · exact s7_l744 d₁ d₂ d₃ s10 s30 s21 s31 s32 s22
      · exact s7_l745 d₁ d₂ d₃ s10 s30 s31 h1u h2l s32 hγ₂
      · exact s7_l746 d₁ d₂ d₃ s10 s30 s31 h1u s32 s22
      · exact s7_l747 d₁ d₂ d₃ s30 s20 s21 s31 h2l s32
      · exact s7_l748 d₁ d₂ d₃ s30 s20 s21 s31 s32 s22
      · exact s7_l749 d₁ d₂ d₃ s30 s20 s31 h1u h2l s32 hγ₂
      · exact s7_l750 d₁ d₂ d₃ s30 s20 s31 h1u s32 s22
    · exact s7_l751 d₁ d₂ d₃ s10 s20 s21 h1u s22 s12
    · exact s7_l752 d₁ d₂ d₃ s20 h0u s11 s21 h2l s22
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((5 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((3 : ℝ) / 8) with s32 | s32
      · exact s7_l753 d₁ d₂ d₃ s20 s30 s11 s31 s22 s32
      · exact s7_l754 d₁ d₂ d₃ s20 s30 s11 s31 s32 s12
      · exact s7_l755 d₁ d₂ d₃ s20 s30 s31 s21 s22 s32
      · exact s7_l756 d₁ d₂ d₃ s20 s30 s31 s21 s32 s12
      · exact s7_l757 d₁ d₂ d₃ s30 h0u s11 s31 s22 s32
      · exact s7_l758 d₁ d₂ d₃ s30 h0u s11 s31 s32 s12
      · exact s7_l759 d₁ d₂ d₃ s30 h0u s31 s21 s22 s32
      · exact s7_l760 d₁ d₂ d₃ s30 h0u s31 s21 s32 s12
    · rcases le_total d₁ ((7 : ℝ) / 8) with s30 | s30 <;> rcases le_total d₂ ((7 : ℝ) / 8) with s31 | s31 <;> rcases le_total d₃ ((1 : ℝ) / 8) with s32 | s32
      · exact s7_l761 d₁ d₂ d₃ s20 s30 s21 s31 h2l s32
      · exact s7_l762 d₁ d₂ d₃ s20 s30 s21 s31 s32 s22
      · exact s7_l763 d₁ d₂ d₃ s20 s30 s31 h1u h2l s32 hγ₂
      · exact s7_l764 d₁ d₂ d₃ s20 s30 s31 h1u s32 s22
      · exact s7_l765 d₁ d₂ d₃ s30 h0u s21 s31 h2l s32
      · exact s7_l766 d₁ d₂ d₃ s30 h0u s21 s31 s32 s22
      · exact s7_l767 d₁ d₂ d₃ s30 h0u s31 h1u h2l s32 hγ₂
      · exact s7_l768 d₁ d₂ d₃ s30 h0u s31 h1u s32 s22
    · exact s7_l769 d₁ d₂ d₃ s20 h0u s21 h1u s22 s12
  · exact s7_l770 d₁ d₂ d₃ s10 h0u s11 h1u s12 h2u

/-- **The order-eight three-coordinate box.**  Every runner of `(1, …, 5, 6 + d₁, 7 + d₂, 8 + d₃)` is lonely
at some positive time, for all `0 ≤ dᵢ ≤ 1` with the two adjacent gaps positive (all speeds distinct). -/
theorem box83 (d₁ d₂ d₃ : ℝ) (h0l : 0 ≤ d₁) (h0u : d₁ ≤ 1) (h1l : 0 ≤ d₂) (h1u : d₂ ≤ 1) (h2l : 0 ≤ d₃) (h2u : d₃ ≤ 1)
    (hγ₁ : 0 < 1 + d₂ - d₁) (hγ₂ : 0 < 1 + d₃ - d₂) : ∀ k : Fin 8, LonelyForSubject (bs83 d₁ d₂ d₃) k := by
  intro k; fin_cases k
  · exact subject0 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject1 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject2 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject3 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject4 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject5 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject6 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂
  · exact subject7 d₁ d₂ d₃ h0l h0u h1l h1u h2l h2u hγ₁ hγ₂

end LRC.SpecN.GridBox83
