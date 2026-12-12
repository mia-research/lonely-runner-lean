# Walls of the top-scale dyadic witness — report v1 (Brief A, 2026-12-12)

Producer output, exploratory. Not reviewed, not accepted; goes to the lead's check and the independent reviewer. No Lean was written or run in this task.

## 0. Frame, ledger, environment

**Frame contract (brief).** Entry and hypotheses: present (seven positive integer readings of one subject, primitive, top scale `k = max(0, v-2)`, `M = 2^(k+3)`, class W). Forced move / clearance to derive: present (edges, components, cascade from `1/(8 min K)`). Paid reuse: present (three scripts in `experiments/n8/lower/`). **Consumer connection: stated only implicitly** (a strictly clear instant is the input of `lonely_nbhd_of_strict`); the brief names no consumer theorem or module that takes this report's output. **Unproved premises:** the brief lists none explicitly; the ones this report depends on are listed in section 6.

**Ledger.** `ESTABLISHED.md` section 2 (PAID) grepped for `dyadic`, `wall`, `strict_of_clr`, `lonely_nbhd`, `top scale`, `lower/`: zero matches. No paid scope covers this object; nothing here reproves a paid module. The Lean names used are cited, not ledger-paid: `LRC.SpecN.DyadicNbhd.strict_of_clr` (axiom footprint `[propext, Classical.choice, Quot.sound]` in the existing artefact `experiments/n8/lower/dyadic_nbhd_axioms_v1.out`, not re-run here) and `lonely_nbhd_of_strict` (`LonelyRunner/LonelyRunner/LRC/Spec/UnitResidueNbhdN.lean:53`, not axiom-checked in this task). Nothing from section 5 (RETIRED) is used.

**Environment.** Python 3.14.3, Darwin 27.2.0, exact integers and `fractions.Fraction` only (no floats anywhere). `PYTHONDONTWRITEBYTECODE=1` (no cache files written). Commands, run from `experiments/n8/lower/walls/`:

```
python3 walls_census_v2.py 20      > walls_census_v2_N20.out
python3 walls_census_v2.py 24      > walls_census_v2_N24.out      (55.8 s user)
python3 walls_exceptions_v1.py 20  > walls_exceptions_v1_N20.out
python3 walls_exceptions_v1.py 24  > walls_exceptions_v1_N24.out
```

Reused read-only: `nu2`, `cascade` from `../low_component_census_v1.py`; `interval` from `../low_component_covered_v1.py` (`witness_D` imported but not needed). **Note on `interval`:** it initialises its left end at the instant itself, so it returns the component intersected with `[t, oo)`. That is correct for a cascade landing (always a left end, checked below) and wrong for a left-sided component. `walls_census_v1.py` used it for Q1 and its cross-check E3 failed on exactly the 470,850 left-sided instants (`walls_census_v1_N20.out`, kept as the record). `walls_census_v2.py` computes the full component; **v2 supersedes v1.**

SHA-256: `walls_census_v2.py` 7fa4c46f…d0, `walls_exceptions_v1.py` 9fe3674e…12, `walls_census_v2_N20.out` 0caf499d…db, `walls_census_v2_N24.out` a848dece…53, `walls_exceptions_v1_N20.out` dfb72842…35, `walls_exceptions_v1_N24.out` 74f13aae…d4 (full hashes via `shasum -a 256` in the directory).

**Populations.** These are all primitive multisets of seven readings in `1..N`, for N = 20 and N = 24. "Realisable" means each value occurs at most twice. [P] That condition is necessary and sufficient for the multiset to be the absolute readings of one subject of an injective arrangement of positive speeds: take the subject speed `s > max K` and the other speeds `s + K` or `s - K`, using both signs for a repeated value. All eight speeds are then positive and distinct.

| N | population | primitive multisets | W members |
|---|---|---|---|
| 20 | all | 645,482 | 321,643 |
| 20 | realisable | 479,630 | 252,266 |
| 24 | all | 2,000,508 | 968,631 (matches the brief's 968,631) |
| 24 | realisable | 1,603,972 | 808,799 |

## 1. Question 1: edges and the component at a clear `u`

**[P] Edge rule.** Write `D = 2^k` and `M = 8D`, with `u` odd, and take a reading `K = 2^i o` with `o` odd. Then `uK mod M = 2^i (uo mod 2^(k+3-i))` for `i <= k+2`, and `i <= k+2` always holds (`v <= k+2`).
- `i < k`: the residue has valuation `i` and so differs from `D` and `7D`. If the reading is clear, it is strictly clear. This is `strict_of_clr`.
- `i = k`: the residue is `D (uo mod 8)`, which lies in `{1,3,5,7}·D`. **Such a reading is always clear.** It sits on the left edge (residue `D`) iff `uo ≡ 1 (mod 8)`, iff `o ≡ u (mod 8)` (every odd square is 1 mod 8). It sits on the right edge (residue `7D`) iff `o ≡ -u (mod 8)`.
- `i = k+1`: the residue is in `{2D, 6D}`. `i = k+2`: the residue is `4D`. Both are always strictly clear.

So, at a clear `u`, the left-edge readings are exactly the valuation-`k` readings with odd part `≡ u (mod 8)`, and the right-edge readings are those with odd part `≡ -u (mod 8)`. Write `C` for the set of odd-part classes mod 8 among the valuation-`k` readings.

**[P] Component.** For each reading `K`, the clear set is the union of the closed intervals `I(K,m) = [(8m+1)/(8K), (8m+7)/(8K)]`, separated by open gaps of length `1/(4K)`. At a lonely `t`, `t ∈ I(K, floor(Kt))`. The component of the lonely set that contains `t` is therefore exactly `[max_K (8m_K+1)/(8K), min_K (8m_K+7)/(8K)]` with `m_K = floor(Kt)`. Its left end equals `t` iff some reading is on the left edge, and its right end equals `t` iff some reading is on the right edge. Hence:
- `u ∈ C` and `-u ∉ C`: the component is `[u/M, R]` with `R > u/M`. It is one-sided to the right (the readings at residue `2^k` have just become clear).
- `-u ∈ C` and `u ∉ C`: the component is `[L, u/M]` with `L < u/M`. It is one-sided to the left.
- `{u, -u} ⊆ C`: the component is the single point `{u/M}`.
- Neither: `u` is strictly clear. This cannot happen for a member of W.

**[P] Mirror.** `u` is clear iff `M - u` is clear (residues map `r -> M - r`), and the map swaps the two edges. One-sided instants therefore come in right/left pairs.

**[T exact] Cross-checks** (every W member and every clear `u`, both N, both populations; `walls_census_v2_N{20,24}.out`, line 2): E1, an edge reading with valuation `!= k`: 0. E2, edge sets differ from the odd-part rule: 0. E3, the component's side or width contradicts the rule above: 0. The landing is not the left end of its full component: 0.

**[T exact] Counts per clear `u` of a W member:**

| N, pop. | right-sided `[u/M, R]` | left-sided `[L, u/M]` | single point |
|---|---|---|---|
| 20 all | 470,850 | 470,850 | 378,626 |
| 20 real | 357,123 | 357,123 | 316,092 |
| 24 all | 1,374,736 | 1,374,736 | 1,148,574 |
| 24 real | 1,115,778 | 1,115,778 | 999,886 |

The full `(n_left, n_right)` distributions are in the `.out` files. Exact components:
- Least positive width at N = 24 (all): `1/736`, at `(2,2,2,4,16,20,23)`, `u = 3`, component `[17/184, 3/32]`.
- Largest at N = 24 (all): `1/4`, at `(1,1,1,1,1,1,3)`, `u = 3`, component `[3/8, 5/8]`.
- Largest at N = 24 (realisable): `3/32`, at `(1,1,2,2,3,3,4)`, `u = 1`, component `[1/8, 7/32]`.
- Further examples are in the `.out` files.

The script computes every component exactly but does not write each one out; listing them is a matter of a print in `walls_census_v2.py`.

## 2. Question 2: members with a positive-width component at some clear `u`

**[P] Characterisation.** A W member has a clear `u` whose component has positive width iff some clear `u` has exactly one of `u, -u` in `C`. Every interior point of such a component is strictly clear for all seven readings: a reading at distance exactly `1/8` at `t` makes `t` an end of `I(K, m)` and hence an end of the component. So `lonely_nbhd_of_strict` has an input instant (cited, section 0). A member is "all-point" iff every clear `u` has `{u, -u} ⊆ C (mod 8)`.

**[P] The `k = 0` law.** When `k = 0` there are no readings of valuation below `k`, so all four `u ∈ {1,3,5,7}` are clear. A `k = 0` member is in W iff `C` meets both `{1,7}` and `{3,5}`, and it is all-point iff `C = {1,3,5,7}`. [T exact] Failures of this law: 0 (both N).

**[T exact] Counts:**

| N, pop. | W | has a positive-width top-scale component | all-point | all-point by k (0 / 1 / 2) |
|---|---|---|---|---|
| 20 all | 321,643 | 293,020 | 28,623 | 25,008 / 2,965 / 650 |
| 20 real | 252,266 | 226,289 | 25,977 | 22,452 / 2,875 / 650 |
| 24 all | 968,631 | 871,366 | 97,265 | 80,349 / 15,930 / 986 |
| 24 real | 808,799 | 718,424 | 90,375 | 73,819 / 15,570 / 986 |

The `C` sets of the all-point members, by `k`, are in the `.out` files. For example, at N = 24 with `k = 1` the sets `(1,7)` and `(3,5)` occur 5,217 times each.

## 3. Question 3: the all-point members

**[T exact] Counts.** The key `(s1, s2, pos, lw)` means: a strictly clear odd numerator exists at scale `k+1` (`s1`) and at scale `k+2` (`s2`); a positive-width lonely component exists somewhere in `(0,1]` (`pos`, from an exact sweep of the blocked windows); the cascade landing's component has positive width (`lw`).

| key | N20 all | N20 real | N24 all | N24 real |
|---|---|---|---|---|
| (F,F,F,F) | 3 | 3 | 3 | 3 |
| (F,F,T,F) | 2,808 | 2,748 | 10,475 | 10,270 |
| (F,F,T,T) | 1,993 | 1,963 | 6,886 | 6,786 |
| (F,T,T,F) | 3,494 | 3,206 | 15,307 | 14,191 |
| (F,T,T,T) | 6,850 | 6,259 | 21,842 | 20,369 |
| (T,F,T,F) | 1,392 | 1,362 | 3,376 | 3,346 |
| (T,F,T,T) | 1,476 | 1,451 | 4,951 | 4,921 |
| (T,T,T,F) | 3,664 | 3,090 | 11,001 | 9,642 |
| (T,T,T,T) | 6,943 | 5,895 | 23,424 | 20,847 |

Read-out at N = 24 (all; the realisable figures are in the table):
- **A strictly clear odd numerator at scale `k+1` or `k+2` exists for 79,901 of 97,265 all-point members. There is none at either scale for 17,364.**
- **A positive-width lonely component in `(0,1]` exists for every all-point member except 3.**
- **The cascade landing has positive width for 57,103. It is a single point for 40,162** (realisable: 37,452 of 90,375).

At N = 20 (all): 23,819 / 4,804 for the strict numerators, all except 3 for a positive-width component, and a landing of positive width for 17,262 against 11,361 points.

**[T exact] Combined over W.** At N = 24 (all), every W member except three has a positive-width lonely component, hence a strictly clear instant, in `(0,1]`: 871,366 + 97,262 = 968,628 = 968,631 - 3. The same three are the only exceptions at N = 20, and all three are realisable.

Examples of the first positive component when there is no strict numerator at `k+1` or `k+2`:
- `(1,1,1,2,3,5,7)`: `[9/56, 7/40]`, while the landing is `1/8`, of width 0.
- `(1,2,3,5,6,8,14)`: `[9/40, 15/64]`, which is also the landing's component, of width `3/320`.

These positive components are not at the dyadic scales `k .. k+2`. **[OBS]** No rule for where they sit has been derived.

## 4. Rule 10 entries

**R10-1. The three members with no positive-width lonely component in `(0,1]`**: `(1,2,3,4,5,6,7)`, `(1,2,3,4,5,7,12)` and `(1,4,5,6,7,11,13)`. All are realisable, and they are the same three at N = 20 and N = 24 (`walls_exceptions_v1_N{20,24}.out`, part (a)).
- (i) Feature [T exact]: `k = 0` and `C = {1,3,5,7}`. The exact lonely set in `(0,1)` is `{1/8, 3/8, 5/8, 7/8}`, which equals the clear top-scale instants. No proper sub-multiset has a lonely set without a positive-width component (every one of the 126 proper sub-multisets was checked), so all seven readings are needed.
- (ii) What forces it: at each `u/8`, the [P] edge rule. The left edge is held by the odd reading `≡ u (mod 8)` and the right edge by the one `≡ -u`. The gaps are covered by explicit chains of blocked windows `(K, j)` = `((8j-1)/(8K), (8j+1)/(8K))`, listed in the `.out` file [T exact]. For `(1..7)`, `(1/8, 3/8)` is covered by `(7,1),(6,1),(5,1),(4,1),(7,2),(3,1)` and `(3/8, 1/2)` by `(5,2),(7,3),(2,1)`. `(1,2,3,4,5,7,12)` uses the same chains with `(12,2)` in place of `(6,1)`. The rest of `(0,1)` follows by `t -> 1-t`.
- (iii) Same mechanism? At the four points, yes: it is the wall of section 1. The covering of the gaps is a different mechanism, and **it is not understood as a rule**. Why exactly these three, and no others, occur among readings `<= 24` is not explained. For these integer readings `lonely_nbhd_of_strict` has no input instant anywhere, so a neighbourhood argument for nearby real arrangements needs another input. That is open.
- Context only, not used as a step and not checked by `citation-verifier`: the literature on tight instances of the lonely-runner bound (Goddyn and Wong, 2006) studies sets of this kind. Whether its list matches these three was not checked.

**R10-2. All-point members whose cascade landing is a single point**: 40,162 at N = 24 (all), 37,452 realisable; 11,361 at N = 20 (all), 10,409 realisable.
- (i) Feature: the landing `t` is an instant at which both edges are held.
- (ii) What forces it, [P] general wall rule: let `t = u/(8R)` in lowest terms, with `u` odd. A reading is on the left edge iff `Ku ≡ R (mod 8R)`, iff `K = R·o` with `o ≡ u (mod 8)`. It is on the right edge iff `K = R·o` with `o ≡ -u (mod 8)`. A point component, `(8m+1)/(8K1) = (8m'+7)/(8K2)`, always has a denominator of the form `8R`. [T exact] The rule holds at every point landing (`walls_exceptions_v1_N{20,24}.out`, part (b'')):
  - N = 24: `R = 2^j` in 36,784 cases, with `j - k ∈ {0, 1, 2}` (36,442 / 330 / 12 cases); `R` with odd part 3 (for example `(3,3,3,3,7,9,21)`, landing `1/24`, edges `3` and `21`) in 3,378 cases.
  - N = 20: `R = 2^j` in all 11,361 cases.
  - Zero-move subcase [P]: the start `1/(8P)`, `P = min K`, has `R = P` and `u = 1`. If it is lonely, the cascade does not move, and its component is a point iff some reading equals `P(8i+7)`. In particular, every `k = 0` all-point member with `P = 1` lands at once on the point `1/8`, because `7 mod 8` is in `C`.
- (iii) Same mechanism? Yes. The top-scale wall of section 1 is the case `R = 2^k`, and this is the same edge rule at another scale `R`. **Not understood:** why, in the moved subcase, the cascade's last exit falls on a wall point (N = 24 all: 1,780 moved landings at width 0; census key (landing != 1/(8 min K), width 0)).

**R10-3. All-point members with no strictly clear odd numerator at `k+1` or `k+2`** (17,364 at N = 24, all). This is not an exception to Q3: all of them except the three of R10-1 have a positive-width component elsewhere. (i) and (ii): where that component sits is **not understood** (see the end of section 3); the exact components are in the sweep.

## 5. Explicit complement (not covered)

- Multisets not in W are not examined here: those with a strictly clear top-scale numerator, and those with no clear top-scale numerator.
- Readings above 24. Every count in this report is finite, for N = 20 and N = 24 only. None is a universal statement.
- Real or non-integer readings, and the transfer of any instant to nearby arrangements (only the cited `lonely_nbhd_of_strict` hypothesis was identified).
- The positions of the positive-width components found by the sweep in Q3.
- The cascade path in the moved subcase of R10-2.
- A characterisation of the multisets of R10-1.
- No Lean statement was written. The [P] items in sections 1, 2 and 4 are derivations on paper, cross-checked exactly on the populations; none of them is formalised.

## 6. Premises this report relies on that it does not prove

- `strict_of_clr` and `lonely_nbhd_of_strict`, as stated in the brief (Lean, cited). The axiom footprint of `strict_of_clr` comes from an existing artefact. `lonely_nbhd_of_strict` was not axiom-checked here.
- The correctness of the reused `cascade` (paid reuse per the brief, read-only).
