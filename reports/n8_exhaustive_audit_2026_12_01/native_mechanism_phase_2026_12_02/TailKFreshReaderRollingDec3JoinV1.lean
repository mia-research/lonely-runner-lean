import TailReturningBRollingDec3EntryV5
import TailKFreshReaderRollingDec3V4
import TailKFreshReaderRollingDec3V5

set_option maxHeartbeats 800000

/-! Consumer join for the accepted actual q=b prefix and the fresh c/f K
selector law. The input is precisely the conditional K-output of
`actual_prefix_qb_resolves_at_K`, retaining that producer's actual q=b, K,
and r witnesses. This lemma resolves the both-active-at-K slice only. -/
namespace N8Review.TailKFreshReaderRollingDec3JoinV1
open Fresh Fresh.Cascade
open N8Review.TailKFreshReaderRollingDec3V5

/-- The exact q=b continuation output type of the accepted actual-prefix
adapter. The profiles are disjunctions, so this does not assume a cleared
core or that either named reader is active at K. -/
/-- Join the accepted actual q=b prefix output to the paid K maximum law.
When both c and f are active at that same actual K, preserve weak maximum
comparisons and exact selector faces: selecting c clears f at c's opening;
selecting f gives c-clear or the strict face 3f<c; another selected reader
is distinct from the already-clear b,x,1. The one-active-at-K cases are not
asserted here. -/
theorem actual_prefix_both_fresh_K_selector
    {ds : Finset ℝ} {b c f x J K r : ℝ}
    (hfc : 7*f<3*c)
    (hKout : K=nextOpening b J ∧
      1/8<K ∧ K<7/8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
      (¬InWay c K ∨ ∃ n : ℤ,
        (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧ |c*K-(n:ℝ)|<1/8) ∧
      (¬InWay f K ∨ ∃ n : ℤ,
        (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧ |f*K-(n:ℝ)|<1/8) ∧
      r∈ds ∧ InWay r K ∧ IsMove ds K (nextOpening r K) ∧
      ((¬InWay c K ∧ ¬InWay f K) →
        r≠1 ∧ r≠b ∧ r≠x ∧ r≠c ∧ r≠f))
    (hc : 0<c) (hf : 0<f) (hcmem : c∈ds) (hfmem : f∈ds)
    (hcK : InWay c K)
    (hfK : InWay f K) :
    nextOpening c K≤nextOpening r K ∧
    nextOpening f K≤nextOpening r K ∧
    (r=c → ¬InWay f (nextOpening c K)) ∧
    (r=f → (¬InWay c (nextOpening f K) ∨ 3*f<c)) ∧
    (r≠c ∧ r≠f → r≠b ∧ r≠x ∧ r≠1) := by
  rcases hKout with ⟨_,_,_,hbclear,hxclear,h1clear,_,_,hr,hwr,hm,_⟩
  exact fresh_pair_actual_K_resolution hc hf hcmem hfmem hbclear hxclear h1clear
    hfc hcK hfK hr hwr hm

#print axioms actual_prefix_both_fresh_K_selector
end N8Review.TailKFreshReaderRollingDec3JoinV1
