# The order-five "27" and the order-eight "14" count different objects (v1)

2026-12-12. Owner, chat: *"the other session is telling me arrangement type via cascade is 27, while
n=8 was 14 ... I dont think we are comparing oranges to oranges"*. Source of the 27: the external note
*Order-five outcome-first cascade audit and outsider hunt* (2026-12-12), §§2B–3; its counts are its own
unless re-run below. Source of the 14: E369, E802, `CASCADE_MECHANISM_v1.md` §5 item 4. Artefacts:
`experiments/n8/compare/outcome_objects_n5_n8_v1.py` (+ `.out`, `_gate.out`), `gate_search_n8_v1.out`,
`gate_vertex_perturb_v1.py` (+ `.out`).

## 1. The two objects

Same cascade at both orders: subject readings normalised by their minimum, `1 = x_1 ≤ … ≤ x_{n−1}`,
`R = n·d_min·t`; reading `x` is clear iff `xR mod n ∈ [1, n−1]`; start at `R = 1`; move to the largest exit
among the blockers. The minimum reading's windows are `W0 = [1, n−1]`, `W1 = [n+1, 2n−1]`, ….

- **O14 (order eight, E369/E802):** the outcome is "no move", or (window, opener rank), where the opener
  is the reading whose exit is the landing. Ranks `2..n−1` can open in `W0` and ranks `1..n−1` in `W1`
  (rank 1 is clear throughout `W0`). Allowed: `1 + (n−2) + (n−1) = 2n − 2`, i.e. **14 at `n = 8`, 8 at
  `n = 5`** [P, counting]. The order-eight record already says these are every combination the
  conversion allows and "not a finding by themselves" (`CASCADE_MECHANISM_v1.md` §5.4), and that the
  list is complete exactly when no arrangement lands at or past 17 (E802, owed). Ties are resolved by a
  rule (smallest entry, then highest rank), so tied openers are not separate classes there.
- **O27 (order-five note):** the *edge signature* at a landing in `W0`: each of ranks `2..n−1` is at an
  exit edge (phase 1), an entry edge (phase `n−1`) or neither. With the note's convention (at `R = 1`
  record only the entry set; at `R > 1` the exit set is nonempty): `2^(n−2) + (3^(n−2) − 2^(n−2)) =
  3^(n−2)`, i.e. **27 at `n = 5`, 729 at `n = 8`** [P, counting]. If exits at `R = 1` are also recorded
  (a reading `x ≡ 1 mod n` sits on its exit edge there), the count is `2·3^(n−2) − 2^(n−2)`: 46 and
  1,394. The note itself says 27 is not a count of order-five cascade types.

So 27 and 14 are not the same kind of count. The like-for-like pairs are **8 against 14** (opener and
window) and **27 against 729** (edge alphabet). Both are fixed by `n` before any arrangement is run.

## 2. The same objects computed at both orders [T exact]

| population | O14 classes seen (untied / allowed) | O27 seen (note convention) | past `W0` |
|---|---|---|---|
| `n = 5`, all integers `2 ≤ b < c < d ≤ 40` (9,139) | 4 / 8: no move; ranks 2, 3, 4 in `W0` | 20 / 27 | 0 |
| `n = 5`, rationals, denominator 20, readings `≤ 40` (30,000) | 4 / 8, plus 3 tied sets (42 cases) | 21 / 27 | 0 |
| `n = 8`, integers 2..60 with repeats (60,000) | 7 / 14, plus 11 tied sets (1,412) | 143 / 729 | 0 |
| `n = 8`, rationals, denominator 12, readings `≤ 40` (30,000) | 7 / 14, plus 10 tied sets (137) | 76 / 729 | 0 |
| `n = 8`, all integers `2 ≤ x_2 < … < x_7 ≤ 16` (5,005) | 7 / 14 | 34 / 729 | 0 |
| `n = 8`, E319's vertex (log line 10753) perturbed by `≤ 10^−4, 10^−5, 10^−6` (3 × 4,000) | `W1` openers 1, 6, 7 (1,600 cases) | — | 1,600 |

Checks of the external note, exact: its three constructed rows `(1,80/21,40/7,60/7)`,
`(1,80/21,60/7,220/21)`, `(1,80/21,40/7,220/21)` land at `21/20` with exit/entry sets `{c}/{b,d}`,
`{d}/{b,c}`, `{c,d}/{b}` as stated; its adversary at `ε = 1/100` lands at `5400/1609 = 6/(16/9+ε)` as
stated. Random searches for a landing past `W0` (200,000 draws each at `n = 8`, readings `≤ 9`,
denominators 24 and 60; at `n = 5`, readings `≤ 6`, denominators 60 and 240) found none
(`gate_search_n8_v1.out`); at order eight the crossings are found from E369's region tree, not by
uniform draws. The vertex itself lands at `2673/2209` in `W0`; the late landing appears only off the
vertex, as with the note's `ε` family at `ε = 0`.

## 3. What the comparison shows

- The 27 and the 14 do not show that order five has more ways to be handled than order eight. Under
  the same object, order eight has more: 14 against 8 (opener and window), 729 against 27 (edge
  alphabet). Each count grows with `n` by its formula.
- One difference is not a counting convention: at order eight the minimum reading's first window can
  be fully blocked and the cascade lands in `W1` (E369 [TREE]; 1,600 exact landings above). At order
  five no landing past `W0` was found in the note's 110,187 inputs (its count) or in the 439,139 here (9,139 + 30,000 + 400,000).
  That every order-five landing is in `W0` is unproved; the note lists it as its missing step. So at
  order five only the `W0` half of the opener catalogue has been seen (4 of 8 classes), while at order
  eight both halves occur.
- Ties: the note keeps simultaneous exits as sets (`bc`, `bd`, `cd`); the order-eight catalogue resolves
  them by rule. Tied sets occur at both orders (table above).

## 4. Status

All counts in §2 are exact finite observations on the stated populations. The formulas in §1 are
counting [P]. Nothing here is a statement about all arrangements; neither 14 nor 27 is a proved list of
arrangement types.
