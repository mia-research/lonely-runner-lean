import Fresh.Cascade
import Fresh.Localisation
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! Local continuation after the actual J selector is b. The old b returns
at K; x stays clear, while c/f either clear at J and enter through an exact
short fresh-return face, or were active at J and are excluded at K by the
paid returned-second law. -/
namespace N8Review.TailReturningBRollingDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailThirdHandover

private theorem captured_exit_data {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    ∃ N : ℤ, |s*U-(N:ℝ)|<1/8 ∧
      s*nextOpening s U=(N:ℝ)+1/8 ∧
      0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  have habs := abs_lt.mp hN
  exact ⟨N,hN,hopen,sub_pos.mpr (lt_nextOpening hs hw),by nlinarith [habs.1]⟩

/-- If a reader cleared at J is active at K, the crossing must enter through
this exact left-edge sliver. Upper endpoint is closed because J may itself
be exactly at the clear boundary. -/
theorem clear_reader_fresh_face {s J K : ℝ} (hs : 0<s) (hJK : J<K)
    (htravel : s*(K-J)<1/4) (hclear : ¬InWay s J) (hactive : InWay s K) :
    ∃ n : ℤ, (n:ℝ)-1/8-s*(K-J)<s*J ∧ s*J≤(n:ℝ)-1/8 ∧
      |s*K-(n:ℝ)|<1/8 := by
  obtain ⟨n,hn⟩ := exists_near_int hactive
  have hK := abs_lt.mp hn
  have hsum : s*K=s*J+s*(K-J) := by ring
  have hdelta : 0<s*(K-J) := mul_pos hs (sub_pos.mpr hJK)
  have hleft : (n:ℝ)-1/8-s*(K-J)<s*J := by nlinarith [hK.1,hsum]
  have hJupper : s*J<(n:ℝ)+1/8 := by nlinarith [hK.2,hsum,hdelta]
  have hJlower : s*J≤(n:ℝ)-1/8 := by
    by_contra h
    have hcross : (n:ℝ)-1/8<s*J := lt_of_not_ge h
    have hnear : |s*J-(n:ℝ)|<1/8 := by
      rw [abs_lt]
      constructor <;> linarith
    exact hclear (by
      apply lt_of_le_of_lt (Fresh.Cascade.distInt_le (s*J) n)
      exact hnear)
  exact ⟨n,hleft,hJlower,hn⟩

/-- A returned b excludes any second reader active both at J and K when its
speed is below 3b. The actual maximum comparison is inside `IsMove`. -/
theorem active_reader_at_J_clears_at_K {ds : Finset ℝ} {b s J K : ℝ}
    (hb : 0<b) (hs : 0<s) (hsmem : s∈ds) (hslo : s<3*b)
    (hwbJ : InWay b J) (hwsJ : InWay s J)
    (hmJK : IsMove ds J K) (hK : K=nextOpening b J) :
    ¬InWay s K := by
  intro hwsK
  have hmove : IsMove ds J (nextOpening b J) := by simpa only [hK] using hmJK
  have hret : 3*b<s ∧ ¬InWay b (nextOpening s (nextOpening b J)) :=
    returned_second_excludes_first hb hs hsmem hwbJ hwsJ hmove (by
      simpa only [hK] using hwsK)
  have hcontra : ¬3*b<s := by linarith [hslo]
  exact hcontra hret.1

/-- The exact opening-gap bound at K keeps x clear after its own opening at J.
The slow ratio is 3x<b; no separate clearance premise is supplied. -/
theorem x_stays_clear_at_returning_b {b x H J K : ℝ}
    (hb : 0<b) (hx : 0<x) (hslow : 3*x<b)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwbJ : InWay b J) (hK : K=nextOpening b J) :
    ¬InWay x K := by
  obtain ⟨N,hN,hxJ,hxJgap⟩ := captured_exit_data hx hwxH
  obtain ⟨_,_,_,hbJgap⟩ := captured_exit_data hb hwbJ
  have hBJ : 0<K-J := by rw [hK]; exact sub_pos.mpr (lt_nextOpening hb hwbJ)
  have hbprod : b*(K-J)<1/4 := by rw [hK]; exact hbJgap.2
  have hratio : x/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hslow])
  have hxprod : x*(K-J)<1/12 := by
    have hbdpos : 0<b*(K-J) := mul_pos hb hBJ
    have hp1 := mul_lt_mul_of_pos_right hratio hbdpos
    have hp2 : (1/3:ℝ)*(b*(K-J))<1/12 := by
      have hp := mul_lt_mul_of_pos_left hbprod (by norm_num : (0:ℝ)<1/3)
      nlinarith
    have hmul : (x/b)*(b*(K-J))=x*(K-J) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hp1
    linarith [hp1,hp2]
  have hphase : x*K=(N:ℝ)+1/8+x*(K-J) := by
    have hj : x*J=(N:ℝ)+1/8 := by simpa only [hJ] using hxJ
    nlinarith [hj]
  have hdelta : 0<x*(K-J) := mul_pos hx hBJ
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · push_cast
    linarith [hphase,hdelta]
  · push_cast
    linarith [hphase,hxprod]

#print axioms captured_exit_data
#print axioms clear_reader_fresh_face
#print axioms active_reader_at_J_clears_at_K
#print axioms x_stays_clear_at_returning_b
end N8Review.TailReturningBRollingDec3V4
