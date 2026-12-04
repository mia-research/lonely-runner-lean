import TailFreshOutsiderYActiveMNDec4V4
import TailKCSelectedDec4V10

set_option maxHeartbeats 800000

/-! Thin postprocessor for the exact c-selected result produced by the raw
prefix V6 join. The c-selected outcome is written as a Prop type, not used as
a theorem proof term. On the V10 right branch, an already-active y selected
at N either differs from the selected outsider (which is already outside the
six), or y's own P opening forces another outsider by the actual-history core.
The clear-at-M/active-at-N fresh-entry face is not included. -/
namespace N8Review.TailFreshOutsiderYActiveMNAdapterDec4V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshOutsiderYActiveMNDec4V4
open N8Review.TailKCSelectedDec4V10

private abbrev CSelectedOutcome (ds : Finset ℝ) (b c f x K : ℝ) : Prop :=
    (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠b ∧
       q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
    (∃ M N q, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ q=b ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       ∃ r∈ds, InWay r N ∧ IsMove ds N (nextOpening r N) ∧
         r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x)

private abbrev CoreAtP (ds : Finset ℝ) (b c f x y P : ℝ) : Prop :=
    3*b<y ∧ 1/8<P ∧ P<7/8 ∧
      ¬InWay 1 P ∧ ¬InWay b P ∧ ¬InWay c P ∧
      ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay y P ∧
      ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧
        q≠1 ∧ q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠y

/-- Postprocess a V10 c-selected outcome. The named hV10 proof is the exact
outcome supplied by `TailKCSelectedRawPrefixJoinDec4V6` after q=b, r=c and
both-active-K branches; the remaining inequalities/window are those V6
derives from its raw B...J history. -/
theorem active_y_MN_postprocess_c_selected_outcome
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds)
    (hxmem : x∈ds) (hymem : y∈ds)
    (hb19 : 19<b) (hcb : 3*c<b) (hfc : 7*f<3*c)
    (hcx : 7*x<3*c) (hxb : 3*x<b)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hK : K=nextOpening b J)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmK : IsMove ds K (nextOpening c K))
    (hyM : InWay y (nextOpening c K))
    (hV10 : CSelectedOutcome ds b c f x K) :
    (∃ M q, M=nextOpening c K ∧ 1/8<M ∧ M<7/8 ∧
       ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
       q∈ds ∧ InWay q M ∧ IsMove ds M (nextOpening q M) ∧ q≠b ∧
       q≠c ∧ q≠f ∧ q≠x ∧ q≠1) ∨
    (∃ M N z, M=nextOpening c K ∧ N=nextOpening b M ∧
       1/8<M ∧ M<7/8 ∧ InWay b M ∧ IsMove ds M N ∧
       1/8<N ∧ N<7/8 ∧
       ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
       z∈ds ∧ InWay z N ∧ IsMove ds N (nextOpening z N) ∧
       z≠1 ∧ z≠b ∧ z≠c ∧ z≠f ∧ z≠x ∧
       ((z≠y) ∨ (z=y ∧ ∃ P, P=nextOpening y N ∧
          CoreAtP ds b c f x y P))) := by
  rcases hV10 with hEarly | hReturn
  · exact Or.inl hEarly
  · rcases hReturn with ⟨M,N,q,hM,hN,hMlo,hMhi,hqb,hwbM,hmMN,
      hNlo,hNhi,hbN,hcN,hfN,hxN,h1N,z,hz,hwz,hmz,hz1,hzb,hzc,hzf,hzx⟩
    by_cases hzy : z=y
    · subst z
      have hyN : InWay y N := hwz
      have hCore := active_y_at_MN_forces_new_at_P hno hmin
        hbmem hcmem hfmem hxmem hymem hb19 hcb hfc hcx hxb
        hHlo hHhi hwxH hJ hwBJ hK hcK hfK hmK hM hwbM hN hmMN
        hyM hyN rfl (by simpa only [hzy] using hmz)
      rcases hCore with ⟨h3by,hPlo,hPhi,h1P,hbP,hcP,hfP,hxP,hyP,
        s,hs,hws,hms,hs1,hsb,hsc,hsf,hsx,hsy⟩
      exact Or.inr ⟨M,N,y,hM,hN,hMlo,hMhi,hwbM,hmMN,hNlo,hNhi,
        hbN,hcN,hfN,hxN,h1N,y,hy mem,hyN,hmz,hz1,hzb,hzc,hzf,hzx,
        Or.inr ⟨rfl,∃ P, P=nextOpening y N ∧ CoreAtP ds b c f x y P⟩⟩
    · exact Or.inr ⟨M,N,z,hM,hN,hMlo,hMhi,hwbM,hmMN,hNlo,hNhi,
        hbN,hcN,hfN,hxN,h1N,z,hz,hwz,hmz,hz1,hzb,hzc,hzf,hzx,Or.inl hzy⟩

#print axioms CSelectedOutcome
#print axioms CoreAtP
#print axioms active_y_MN_postprocess_c_selected_outcome
end N8Review.TailFreshOutsiderYActiveMNAdapterDec4V1
