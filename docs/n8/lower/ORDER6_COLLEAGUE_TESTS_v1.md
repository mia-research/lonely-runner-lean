# Order six — tests a colleague could run, and what each outcome would decide (v1)

Order-six model under RULES v6 rule 3 (a lower-order study case, not an order-eight step). Date 2026-12-13.
Log E1070. Companion to `ORDER6_PLAN_v4.md`. Owner, chat 2026-12-13: *"please provide a document of things
this agent could test, experiment and the outcomes would assist you"*.

Conventions as in the plan: readings `1 ≤ b ≤ c ≤ d ≤ e`, `R = 6t`; reading `q` is clear at `R` iff
`6k + 1 ≤ qR ≤ 6k + 5`, blocks iff `|qR − 6l| < 1` (open zone), exit `(6l + 1)/q`; the actual cascade takes
the largest exit of all current zones. No runner is at speed 0: readings are differences from a moving
subject. Exact rationals throughout; a test on samples is [OBS] and should say so.

## 0. Where the Lean stands (so tests aim at what is open)

[L] means built in the nested repo with `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

| region | Lean | grade |
|---|---|---|
| `1 ≤ b ≤ 8`, consecutive ratios `≤ 2` | 13 route-C trees (`OrderSixAct*N`) | [L], landing `R < 11` |
| `b ≤ 25/24` | `six_slow_end` | [L] |
| `e ≥ 5d` | `six_high_fast` | [L] |
| three chain cones (spread-out inputs) | `OrderSixChainN` | [L] |
| `b ≥ 100`, `d − b ≤ 8` | `six_high_bounded` (`OrderSixHighN`) | [L] (`gap/order6_gap_axioms_v1.out`) |
| `8 < b < 100`, ratios bounded | none | open |
| `b ≥ 100`, `d − b > 8`, `e < 5d` | none | open |
| large ratios outside the cones, any `b` | none | open |

The open rows are where a test helps. A test of a region already in Lean is useful only as a regression check.

## 1. Data supplied

Folder `experiments/n8/lower/order6/colleague/`, generator `order6_colleague_data_v1.py` (exact fractions):

- `exceptions35.txt`: the 35 inputs `(b, c, d)` where no lap of `b` in `[1, 5]` holds a common clear piece of
  `b, c, d` of length `2/d` (11 from E1067, 24 from the proportional-ratio probe). `e` is free in them.
- `chain_uncovered_b8.txt` (553 inputs) and `chain_uncovered_b1e6.txt` (500 inputs): `(b, c, d, e)` with
  ratios log-uniform in `[1, 50]` that none of the Lean cones covers (cone conditions only, not the cascade).
- Route-C tree data: `experiments/n8/lower/order6/routeC/order6_c_tree_*_v1.json` (keys `info`, `cons`,
  `words`, `tree`); each leaf is a box of `(x, y, z, u) = (1/b, 1/c, 1/d, 1/e)` with its actual move word.

## 2. Tests

Each test names its object, what to compute, and what each outcome would change in the plan.

**T1. Landing past `R = 5` for `8 < b < 100`, ratios at most `2`.** Sample `(b, c, d, e)` with `b` in
`(8, 100)` and consecutive ratios in `[1, 2]`; run the actual cascade from `R = 1` exactly; record the first
fixed landing and the move word. Report every input with landing `≥ 5`, with its word and the reading that
blocks at `R = 5` (or that sets the move across it).
- None found in a large sample: supports a cover of this range by windows in `[1, 5)`, as at `b ≥ 100`
  (`six_high_bounded` uses only `R ∈ [1, 5)`).
- Some found: a `[1, 5)` cover is impossible there; the range needs trees or a window reaching past the slow
  gate at `R = 5` (E1066's witness has `b = 2`; whether crossers exist above `b = 8` is the question).

**T2. The 35 exceptions: maximal inherited components (your note §1) and the actual prefix (your §4).**
For each input in `exceptions35.txt`, for several `e` (for example `e = d`, `e = d + 1/2`, `e = 2b`,
`e = 3b + 1`, `e = 5d − 1/10`): the four maximal inherited components `I(Q₄; k)` from each omitted reading's
order-five first landing, whether each is pinched, the actual order-six prefix from `R = 1` and its first
landing. Classify: (a) another component or an AP edge saves the landing; (b) an earlier blocker wins;
(c) the contact graph changes.
- Our Rule 10 (ii) for these 35 is not understood (9 laps go against the frozen-offset heuristic, plan §4).
  A classification that is the same for all 35 would be a candidate for (ii); a split would say which
  mechanism to formalise for `8 < b < 100`, where 32 of the 35 lie.

**T3. Offsets above `8` at high speed.** Sample `b ≥ 100`, `e < 5d`, consecutive ratios in `[1, 2]`, with
`d − b > 8` (offsets proportional to `b`). For each input report the first `R ∈ [1, 5)` where all five are
clear and the length of the `(b, c, d)` common clear piece around it (exact). Also the affine family
`(1, 10K, 16K, 18K, 34K)` of your handover note at `K = 7, 13, 19`.
- Our far lemma needs `b, c, d` to keep a common piece in every lap of a window of length `1/8`; with offsets
  proportional to `b` the pieces move by a bounded amount per lap only if the ratios are fixed. An outcome
  that the first clear `R` stays below a fixed bound with pieces of length at least `c₀/b` would say the same
  two lemmas extend with offsets replaced by ratios; long gaps between pieces would say they do not.

**T4. The chain-uncovered inputs.** For each input in `chain_uncovered_b8.txt` and
`chain_uncovered_b1e6.txt`: the actual first landing and move word; which single reading, if omitted,
leaves a quartet whose maximal inherited component (your note §1) has length at least `2/q` for the omitted
`q` (then `exists_clear_before_six` applies).
- If most inputs have such an omission: a "maximal inherited component" cone (a sharpening of our
  `lift_interval`, which uses only the inner half-width `1/(5M)`) would cover them; we would formalise it.
- If not: the large-ratio residual needs a different mechanism; the words would say which.

**T5. Two-wall slice against the tree chambers.** Your slice `b = 2`, `c = 1451/500`, `e = 501/100`,
`3797/1000 ≤ d ≤ 4` lies in tree box `B2_5o2` (`order6_c_tree_B2_5o2_v1.json`). Compare its walls
`d = 19/5` and `d = 9519/2500` with the split hyperplanes the tree uses on that slice (`z = 1/d` fixed
`x, y, u`), and the tree leaves' words with your three outcomes.
- Agreement: the trees' chambers are actual walls (the first-wall comparison open since plan v2).
- Disagreement: the tree splits are LP artefacts and its words are not chamber invariants; that affects
  whether "types listed by branch" (plan §5 step 5) can be read off the trees.

**T6. Near-multiple resonance below `b = 100`.** Our near covers `near_k` take `e = kb + E'`, `k ≤ 5`, `|E'| ≤ 350/13`
(`E' ≥ 0` for `k = 1`), with `b ≥ 100`, `b ≤ c ≤ d ≤ e`, `0 ≤ c − b`, `d − b ≤ 8`. For `b` in `(8, 100)`, sample `e` within `1` of `2b, 3b, 4b, 5b` and `c, d` within offsets
`8` of `b`; report the first all-clear `R` and whether it lies within one lap (`6/b`) of `R = 1`.
- First clear `R` near `1` throughout: the near box method should extend downward with the same shape.
- Not: the resonance needs laps beyond the first window, a different lemma.

**T7. Fourfold pinch at tree leaves that land at or past `R = 5`.** In the tree data for `b ∈ [2, 4]` the
float landing reaches `8.636`. For leaves whose word crosses `R = 5`, apply your fourfold-pinch test with
maximal components.
- A uniform pinch pattern there, absent from leaves landing below `5`, would be a native statement of what
  gate crossing needs at order six; we would state it as a lemma and test it against T1's crossers.

## 3. What is not asked

- No test of a region already in Lean is needed except as a regression check.
- Classical witnesses (BHK, Renault, Barajas–Serra) are outside the native route of the plan; tests should
  report the actual cascade, not a classical witness.
- Counts on samples are [OBS]; an exact or Lean result should say which.
