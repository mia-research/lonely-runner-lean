import Root1EndpointSlowTransferV4

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work items 3 and 4,
task RW3-ROOT1-PHYSICAL). NOT compiled here; root owns the compiler.

Generic scoped transport from a NORMALIZED fixed cascade to the physical
subject. No anchor dependency: the normalized `CascadeFixes (readings g) (1/8)`
is a LOCAL premise of `physical_of_normalized_cascadeFixes`, discharged only by
a consumer that proves it.

Physical data, as in the accepted `H1PhysicalAdapterV2`:
  * `hv : IsArrangement v`: eight positive, pairwise distinct physical speeds;
    no runner stationary, no stationary-frame convention;
  * subject `k`, `hm : IsDmin v k m` (so `0 < m`);
  * `himage : image g univ = image (d ↦ d/m) (disparitySet v k)`: the
    explicit normalized-image identification. It is a hypothesis; nothing here
    infers it, and nothing asserts that every physical arrangement has one with
    `Root1Domain g`.
Normalized readings may tie (the image is a Finset); physical speeds stay
distinct through `hv`.

Chain (all paid Fresh.Cascade APIs, no generic law re-proved):
  1. fixed index N of the normalized cascade: `IsMove (seq N) (seq N)`, hence
     `LonelyAt (readings g) (seq N)` by `isMove_self_iff`;
  2. `1/8 = seq 0 ≤ seq N` by `start_le_seq` (positive readings);
  3. time rescaling `t = s/m`: `d·(s/m) = (d/m)·s` and `d/m ∈ readings g` by
     `himage`, so `LonelyAt (disparitySet v k) (s/m)`;
  4. `IsolatedAt v k (s/m)` by `isolatedAt_iff_lonelyAt`; `Isolation v k`;
  5. physical `CascadeFixes (disparitySet v k) (1/(8m))` by the already-paid
     `cascadeFixes_iff_isolation` (direction Isolation → CascadeFixes)
     [PROVISIONAL: counting tool] (existing converter; no new budget proof).
-/

namespace N8Review.Root1PhysicalTransportDec4V1

open Fresh Fresh.Cascade

/-- A fixed normalized cascade has a lonely instant no earlier than its start:
the fixed index gives a self-move, `isMove_self_iff` turns it into loneliness,
and `start_le_seq` orders it after the start. -/
theorem lonely_of_cascadeFixes {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d)
    {t₀ : ℝ} (h : Fresh.CascadeFixes ds t₀) :
    ∃ s : ℝ, t₀ ≤ s ∧ Fresh.Cascade.LonelyAt ds s := by
  obtain ⟨seq, hs0, hmv, N, hN⟩ := h
  have hself : Fresh.IsMove ds (seq N) (seq N) := by
    have h1 := hmv N
    rw [hN] at h1
    exact h1
  refine ⟨seq N, ?_, (Fresh.Cascade.isMove_self_iff hpos).mp hself⟩
  rw [← hs0]
  exact Fresh.Cascade.start_le_seq hpos hmv N

/-- Normalized readings are positive, from the image identification and the
positivity of physical disparities (distinct physical speeds). -/
theorem normalized_readings_pos {v : Fin 8 → ℝ} (hv : Fresh.IsArrangement v)
    {k : Fin 8} {m : ℝ} (hm : Fresh.IsDmin v k m) {g : Fin 7 → ℝ}
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k)) :
    ∀ d ∈ N8Review.Parent2529CascadeV3.readings g, 0 < d := by
  have hmpos : 0 < m := Fresh.Cascade.disparitySet_pos hv k m hm.1
  intro d hd
  have hd' : d ∈ Finset.image (fun e : ℝ => e / m) (Fresh.disparitySet v k) := by
    rw [← himage]
    exact hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
  exact div_pos (Fresh.Cascade.disparitySet_pos hv k e he) hmpos

/-- Time rescaling `t = s/m`: a lonely normalized instant `s` gives a lonely
physical instant `s/m` for the subject's disparities. -/
theorem physical_lonely_of_normalized {v : Fin 8 → ℝ} {k : Fin 8} {m : ℝ}
    {g : Fin 7 → ℝ}
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k))
    {s : ℝ}
    (hl : Fresh.Cascade.LonelyAt (N8Review.Parent2529CascadeV3.readings g) s) :
    Fresh.Cascade.LonelyAt (Fresh.disparitySet v k) (s / m) := by
  intro d hd
  have hmem : d / m ∈ N8Review.Parent2529CascadeV3.readings g := by
    show d / m ∈ Finset.image g Finset.univ
    rw [himage]
    exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hscale : d * (s / m) = d / m * s := by ring
  rw [hscale]
  exact hl (d / m) hmem

/-- The physical start bound is the rescaled normalized start:
`1/(8m) = (1/8)/m ≤ s/m` whenever `1/8 ≤ s`. -/
theorem physical_time_after_start {m s : ℝ} (hmpos : 0 < m)
    (hs : (1/8:ℝ) ≤ s) : 1 / (8 * m) ≤ s / m := by
  have he : 1 / (8 * m) = (1/8:ℝ) / m := by ring
  rw [he]
  exact div_le_div_of_nonneg_right hs hmpos.le

/-- Generic scoped transport. The normalized `CascadeFixes` is a LOCAL tool
premise; it is not supplied here. -/
theorem physical_of_normalized_cascadeFixes {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ} (hm : Fresh.IsDmin v k m)
    {g : Fin 7 → ℝ}
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k))
    (hfix : Fresh.CascadeFixes (N8Review.Parent2529CascadeV3.readings g) (1/8)) :
    ∃ s : ℝ, (1/8:ℝ) ≤ s ∧
      Fresh.Cascade.LonelyAt (N8Review.Parent2529CascadeV3.readings g) s ∧
      1 / (8 * m) ≤ s / m ∧
      Fresh.IsolatedAt v k (s / m) ∧
      Fresh.Isolation v k ∧
      Fresh.CascadeFixes (Fresh.disparitySet v k) (1 / (8 * m)) := by
  have hmpos : 0 < m := Fresh.Cascade.disparitySet_pos hv k m hm.1
  have hpos := normalized_readings_pos hv hm himage
  obtain ⟨s, hs, hl⟩ := lonely_of_cascadeFixes hpos hfix
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have htime : 0 < s / m := div_pos hspos hmpos
  have hphys : Fresh.Cascade.LonelyAt (Fresh.disparitySet v k) (s / m) :=
    physical_lonely_of_normalized himage hl
  have hiso : Fresh.IsolatedAt v k (s / m) :=
    (Fresh.Cascade.isolatedAt_iff_lonelyAt v k (s / m)).mpr hphys
  have hIsol : Fresh.Isolation v k := ⟨s / m, htime, hiso⟩
  -- [PROVISIONAL: counting tool] existing paid converter
  -- `cascadeFixes_iff_isolation` (Isolation → CascadeFixes direction, built on
  -- `exists_fixed_of_lonely`); no new budget or termination proof here.
  have hCF : Fresh.CascadeFixes (Fresh.disparitySet v k) (1 / (8 * m)) :=
    (Fresh.Cascade.cascadeFixes_iff_isolation hv hm).mp hIsol
  exact ⟨s, hs, hl, physical_time_after_start hmpos hs, hiso, hIsol, hCF⟩

#print axioms lonely_of_cascadeFixes
#print axioms normalized_readings_pos
#print axioms physical_lonely_of_normalized
#print axioms physical_time_after_start
#print axioms physical_of_normalized_cascadeFixes

end N8Review.Root1PhysicalTransportDec4V1
