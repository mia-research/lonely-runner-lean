APPROVE-EXACT-SCOPE

Independent review (ZCode, fresh context, 2026-12-04) of the frozen pair
`ClaudeTailNativeRecaptureMapDec4CoreV1.lean` (14 axiom prints) and
`ClaudeTailNativeRecaptureMapDec4JoinV1.lean` (1 axiom print), per
`ZCodeBriefReviewNativeRecaptureMap2026_12_04_v1.txt`. Correctness AND frame
reviewed; no repair; no compiler run; shasum and grep only.

## 1. Findings table

| id | file:line | severity | verbatim quote | why |
|----|-----------|----------|----------------|-----|
| (none) | — | — | — | No hit in any hunt category (a)–(j); see §5. |

Non-finding note (zero impact, already in the check log, listed only for
completeness): `CoreV1.check_v1.log:1` —
"warning: unused variable `hf`" at CoreV1.lean:148 (`fresh_x_entry_at_T`
declares `hf : 0<f` which its proof does not use; `3*f<c` is taken directly as
`hfc3`). Statement-level only; exit 0; no mathematical effect.

## 2. Approval evidence per public theorem (IsMove inputs and active-maximum facts)

1. `slow_entry_after_fast_step` (CoreV1:98). IsMove input: `hmU : IsMove ds U V`
   (CoreV1:103). Active-maximum facts: the selector alternative at V comes from
   `selected_step_dichotomy hmin hs hsU (… hmU)` (CoreV1:129), which is built in
   the checked RecaptureCoreV2 from `isMove_step`/`captured_max` — the actual
   maximum over ACTIVE readers only (readers with `InWay` at V; ties retained by
   `≤`). All other conclusions are own-phase and travel arithmetic from the
   opening identities `hU`, `hV` and `InWay`/clear facts; the helper does not
   take q's selection at T (CoreV1:17: "q's selection at T is NOT a premise."),
   so no selected move is inferred from an opening identity.
2. `retained_through_step` (CoreV1:136). No IsMove input: an exact local travel
   bound attached to the named opening `W = nextOpening q V` with explicit
   budget `hsum : g+ρ*(1/4)≤3/4` (CoreV1:139), allowed by contract rule 7.
   Callers apply it to actual moves only (see 4).
3. `fresh_x_entry_at_T` (CoreV1:147). Entry data only; no selection claimed at
   T. Label advance `nx+1≤k` from `x*J=nx+1/8` plus the actual travels
   (CoreV1:171–175); `14*y<15*x` by contradiction against `3/4<x*(T−J)`
   (CoreV1:176–180); y clear at T from `y*(T−P)<5/24` (CoreV1:186–188).
4. `fresh_x_selected_at_T` (CoreV1:193). IsMove input: `hmT : IsMove ds T V`
   (CoreV1:203), fed to `slow_entry_after_fast_step` with
   (q,s,T,U,V) = (c,x,S,T,V) (CoreV1:216–218). Active-maximum facts: dichotomy
   at V (`hdich`, CoreV1:218) with y excluded by the derived `¬InWay y V`
   (CoreV1:227–228, via `retained_through_step` on the actual x step);
   `(InWay c V → 3/4<c*(V−T))` is conditional, not a clearance claim.
5. `actual_word_fresh_x` (CoreV1:299). IsMove inputs: `hmK : IsMove ds K
   (nextOpening f K)` (CoreV1:308) and `hmT : IsMove ds T V` (CoreV1:316).
   Active-maximum facts: the paid returned-second law
   (`returned_second_excludes_first`) applied to the actual K maximum inside
   `chain_bounds` (CoreV1:262–263), and the actual dichotomy at V as in 4. The
   L→M…S→T selections are NOT premises here — only the opening identities
   R=nextOpening c P, S=nextOpening f R, T=nextOpening c S are used (per its
   docstring, CoreV1:295–298); the join supplies and returns them.
6. `actual_word_fresh_x_join` (JoinV1:31). IsMove inputs, all explicit
   hypotheses: `hmDE, hmEF, hmFG, hmGH, hmHJ, hmJK, hmKL, hmLM, hmMN, hmNP,
   hmPR, hmRS, hmST, hmTV` (JoinV1:41–60). Active-maximum facts: as in 5
   (returned-second at the actual K maximum; actual dichotomy at V), plus
   `tail_state_excludes_lonely` (JoinV1:97–98) which only strengthens a lonely-V
   alternative to `LonelyAt ds V ∧ 7/8≤V`; it never manufactures a move. The six
   branch moves are returned unchanged: `⟨hmLM,hmMN,hmNP,hmPR,hmRS,hmST⟩`
   (JoinV1:100).

## 3. Exact scope per public theorem

All statements are exact-rational, normalized-cascade statements over a finite
reading set `ds` with `hmin : ∀ u∈ds, 1≤u`; no density, coverage, recurrence,
window floor, clock, budget or literature template is invoked anywhere in the
two sources (verified by full read of both subjects and every imported module
listed in §6).

1. `slow_entry_after_fast_step`. Entry state: fast reader q in way at T with
   `U = nextOpening q T`; slow reader s with `3*s≤q`, clear at T, in way at U;
   `V = nextOpening s U`; actual move U→V supplied. Conclusion: exact phases
   `q*U=mq+1/8`, `s*V=k+1/8`; `T<U<V`; `s*(U−T)<1/12`; strip
   `k−1/8−1/12<s*T≤k−1/8`, `k−1/8<s*U<k−1/24`; `1/6<s*(V−U)<1/4`;
   `1/2<q*(V−U)` with recapture only above `3/4`; q clear at U, s clear at V;
   lonely at V or actual selector r≠s with `(InWay r U → 3*s≤r)`. Supplied
   premises retained: all of the above are hypotheses. Complement: q's
   selection at T not required nor concluded; other active readers at V
   unclassified; conditional local theorem.
2. `retained_through_step`. Entry state: s with own phase at A and cumulative
   travel `s*(V−A)≤g`, `s≤ρ*q`, q in way at V, `W=nextOpening q V`,
   `g+ρ/4≤3/4`. Conclusion: `¬InWay s W`. Local only; no move input.
3. `fresh_x_entry_at_T`. Entry state: history phases/travels
   `x*J=nx+1/8`, `y*P=ny+1/8`, `x*(N−J)<43/180+1/12`, `y*(P−N)<1/4`,
   `c*(R−P)<1/4`, `f*(S−R)<1/4`, `3*f<c`, `15*x<7*f`, `J<N<P<R<S`,
   `InWay c S`, `T=nextOpening c S`, x clear at S, in way at T. Conclusion:
   label advance `nx+1≤k`; `3/4<x*(T−J)`; `14*y<15*x`; strip
   `k−1/8−7/180<x*S≤k−1/8`, `k−1/8<x*T<k−31/360`;
   `x*nextOpening x T=k+1/8`; `y*(T−P)<5/24`; y clear at T. Complement: no
   selection at T; strip occupancy undecided.
4. `fresh_x_selected_at_T`. As 3 plus `V=nextOpening x T` and the actual move
   `IsMove ds T V`. Conclusion adds: `x*V=k+1/8`; `19/90<x*(V−T)<1/4`;
   `c*T=mc+1/8`; `1/2<c*(V−T)`; conditional `(InWay c V → 3/4<c*(V−T))`;
   `y*(V−P)<10/21`; y clear at T and V; x clear at V; lonely at V or actual
   selector `r∉{x,y}` (r≠x, r≠y) with `(InWay r T → 3*x≤r)`. Complement: f, b,
   outsiders at V not classified; c's possible recapture conditional.
5. `actual_word_fresh_x`. Same conclusion as 4 (plus `1/8<V` and
   `x*J=(nx)+1/8` returned), from the actual word's opening identities
   H→J(x)→K(b)→L(f)→M(c)→N(b)→P(y)→R(c)→S(f)→T(c) with the explicit inputs
   `hmK`, `hmT`; chain bounds derived from paid
   `actual_HJK_endpoint_bound` and `returned_second_excludes_first`.
   Complement: does not take or return L→M…S→T selections; the join does.
6. `actual_word_fresh_x_join`. Entry state: raw B…J prefix under the
   conditional tail state `NoFirstClear ds`, the accepted raw premises
   (memberships of b,c,f,x,y; `x≠b,c,f,1`; `19<b`; `19/3<c`; `3*c<b`;
   `1/8<E<1/3`; the prefix identities/moves B…J; c,f active at K; actual
   K→L f-selection; c active at L; b at M; y at N; c at P; f at R; c at S;
   x clear at S, in way at T; `V=nextOpening x T`; actual T→V) and the six
   supplied branch moves L→M, M→N, N→P, P→R, R→S, S→T. Conclusion:
   `7*f<3*c ∧ 3*x<b ∧ 15*x<7*f`; the six moves returned unchanged; the full
   fresh-x package of 5 including `1/8<V`; lonely V retained only with
   `7/8≤V`. Supplied premises retained: every input above; NoFirstClear is a
   hypothesis (conditional tail state), used only through
   `tail_state_excludes_lonely` on the strict window interior.
   Complement (not covered, matching the worker's ReportV1 §5): f's state at
   V; c recaptured at V but not selected; b, outsiders and fresh entrants at
   V; anchor beyond 7/8; x active at T but not selected; other selectors at
   P, R, S; x strip occupancy; the prefix alternatives outside the supplied
   branch. This pair identifies a repeated mechanism (map instance 3; the
   LOW (b,y,M,N,P) and fresh-f (c,f,P,R,S) instances live in the checked
   CoreV2/FAfterC modules, not instantiated here); it is NOT a global
   closure and claims none.

## 4. Brief's three ALSO questions

(1) Every move an explicit IsMove input passed through? YES. All fourteen
`IsMove` hypotheses of the join are explicit inputs (JoinV1:41–60); the six
branch moves are returned verbatim (JoinV1:100). The core uses only `hmK` and
`hmT`. No selected move is inferred through the selection-free helper:
`slow_entry_after_fast_step` derives its dichotomy at V solely from its own
`hmU` input via the paid `selected_step_dichotomy`; its strip/travel outputs
never assert a selection ("q's selection at T is NOT a premise.", CoreV1:17).

(2) The f-selected word's 3b<y and P<314/399 kept out of this c-selected word?
YES. Grep over both subject files finds no occurrence of `314`, `399`, or any
`3*b<y` derivation (the only b-bounds are the supplied `19<b`, `3*c<b` and the
producer's `3*x<b`). `hmMN : IsMove ds M N` is carried as a supplied input with
no H1-style returned-second consequence drawn from it; `chain_bounds` is a
verbatim copy of the checked RecaptureCoreV2 helper using the c-selected-word
bound `N<2869/4332+7/60+7/180+1/76`, and no P<7/8-type bound appears — a lonely
V is kept explicitly with `7/8≤V` (JoinV1:71). Per the handover Lesson 3, no
bound moves between entry histories.

(3) "Clear at S" and "active at T" both explicit InWay facts? YES.
`(hxS : ¬InWay x S) (hxT : InWay x T)` at CoreV1:155, CoreV1:202, CoreV1:315
and JoinV1:59.

## 5. Hunt categories (a)–(j): each checked, no hit

(a) No "selected/actual" fact from an opening identity — every `IsMove` in the
subjects is an explicit hypothesis; dichotomy outputs come from
`isMove_step` (the framework's actual maximum) on supplied moves.
(b) No circularity — `hmT`/`hmU` are used only for the dichotomy; strip, label
advance and 14y<15x derive from phases/travels; `chain_bounds` uses the paid
returned-second law on its exact actual-move premise.
(c) No non-active reader enters a maximum — `captured_max`/`IsMove` quantify
over readers with `InWay` at the instant only.
(d) No tie dropped, no open/closed face dropped — `retained_under_max` handles
the equality branch (`rw [← heq]`); weak `3*s≤q` faces kept; lonely V kept at
the closed face `7/8≤V`.
(e) No ratio helper with a wrong denominator — every `ratio_travel[_le]` call
site checked (s vs q; x vs c,f; y vs c,f,x; y vs x with ρ=15/14); each uses the
gap of the multiplying reader.
(f) No phase identity or cast without derivation — all phases from
`exists_near_int`/`nextOpening_eq`/`field_simp`; integer steps proved
(`int_step`, and `label_advance` in the checked import).
(g) No bound from a different entry word/history — see ALSO (2).
(h) No local travel bound used as a global budget — every bound is attached to
a named segment or a named cumulative instant with explicit g.
(i) No conclusion stronger than proved — all terminal facts are disjunctions
(lonely-or-actual-selector) or conditionals (`InWay c V → …`); "lonely" is
never claimed where the statement gives lonely-or-outsider.
(j) No imported lemma hides density, coverage, recurrence, window floor, clock,
budget or literature template — full read of CoreV2, KFReturnJoinV2,
TailFreshAtEGapRatioDec3V3/V1, TailKFreshReaderRollingDec3V3/V4/V5/V8,
TailReturningBRollingDec3EntryV5, TailFreshOutsiderRollingDec3EntryV4/V4,
TailThirdHandoverV2, ComparableTailFirstMovesV1/ApplicationV1,
Fresh.Cascade, Fresh.Localisation, Fresh.Framework: only cascade objects
(boundary set/InWay/IsMove/nextOpening/LonelyAt), exact window arithmetic
(`clear_of_window`), and own-phase algebra. The tagged counting step
(`exists_fixed_of_lonely`) is not in any dependency path of the subjects.

## 6. Declaration inventory and #print axioms

CoreV1 — 14 declarations, 14 `#print axioms` lines present (CoreV1:354–367):
private `opening_gap`, `own_phase`, `ratio_travel`, `ratio_travel_le`,
`gap_time`, `clear_after_phase`, `recapture_window`, `int_step`,
`chain_bounds`; public `slow_entry_after_fast_step`, `retained_through_step`,
`fresh_x_entry_at_T`, `fresh_x_selected_at_T`, `actual_word_fresh_x`.
JoinV1 — 1 declaration, 1 `#print axioms` line present (JoinV1:104): public
`actual_word_fresh_x_join`.
Check records: `…CoreV1.check_v1.json` exit 0, source sha256
`ed37f3e058132401f0aa1da4ec0cbc8569e6bffe59646b3825ac8f68649407e3`, 14 axiom
rows, all `propext, Classical.choice, Quot.sound`; `…JoinV1.check_v1.json`
exit 0, source sha256 `9dea39ff647570767bec38670cc48d3cf890563edb9c344ea2a4138
2500bdc29`, 1 axiom row, same standard axioms. No sorry/admit/native_decide/new
axiom in either source.

## 7. Premises the theorems still take as supplied (join, summary)

`NoFirstClear ds`; `hmin`; memberships b,c,f,x,y∈ds; `x≠b,c,f,1`; `19<b`;
`19/3<c`; `3*c<b`; `1/8<E<1/3`; prefix identities/moves B→C→D→E→F→G→H→J→K→L
(incl. `IsMove ds D E`, `IsMove ds E F`, `IsMove ds F G`, `IsMove ds G H`,
`IsMove ds H J`, `IsMove ds J K`, `IsMove ds K (nextOpening f K)`); `¬InWay f C`;
`¬InWay c E`; c,f active at K; `¬InWay c M`-free raw facts: c at L, b at M,
y at N; supplied actual moves `IsMove ds L M`, `IsMove ds M N`, `IsMove ds N P`,
`IsMove ds P R`, `IsMove ds R S`, `IsMove ds S T`; c at P and S, f at R; x
clear at S, in way at T; `V=nextOpening x T`; actual move `IsMove ds T V`.
The core additionally retains only what its own statements list (§3).

## 8. Reviewed hashes (shasum -a 256, this session)

- ClaudeTailNativeRecaptureMapDec4CoreV1.lean
  `ed37f3e058132401f0aa1da4ec0cbc8569e6bffe59646b3825ac8f68649407e3`
  (matches brief line 5, FrozenV1, and check_v1.json)
- ClaudeTailNativeRecaptureMapDec4JoinV1.lean
  `9dea39ff647570767bec38670cc48d3cf890563edb9c344ea2a41382500bdc29`
  (matches FrozenV1 and check_v1.json)
Dependency sources re-hashed and matching their pinned check-record values:
ClaudeTailFreshYRecaptureDec4CoreV2 `e199f493…07c07`; ClaudeTailKFReturnDec4
JoinV2 `842af007…8703`; TailKFreshReaderRollingDec3V8 `f70ee853…f039`;
TailThirdHandoverV2 `11381f14…ab2e`; TailKFreshReaderRollingDec3V4
`7dd0cd3b…d7b8`; TailFreshAtEGapRatioDec3V3 `efa5700e…9563`;
TailFreshOutsiderRollingDec3EntryV4 `1e46457b…d1b0`;
ComparableTailFirstMovesV1 `d2c6be51…c729`; TailReturningBRollingDec3EntryV5
`feea8198…40c5`; Fresh/Cascade `12651793…2eb0f`; Fresh/Localisation
`92c5e69a…e9b60`; Fresh/Framework `092893c3…f5d33`.

Worker's own account (ClaudeTailAfterXFastReturnDec4ReportV1.md) treated as
claims throughout; where it describes this pair it agrees with the sources as
read (e.g. its §0.2 word and supplied-move list match JoinV1's hypotheses).
