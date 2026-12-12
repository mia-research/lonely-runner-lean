# Order six: the slow window fails (both φ(6) anchors blocked at every failure found); it holds for `e ≥ 5d` and near the AP (v1)

2026-12-13. Log E1066. Owner, chat 2026-12-13: *"Yes, start order six"*. Fourth rung of the lower-orders
programme, after `ORDER3_DISPLACEMENT_v3.md`, `ORDER4_DISPLACEMENT_v4.md`, `ORDER5_DISPLACEMENT_v14.md` and
the order-five Lean routes (`ORDER5_LEAN_PLAN_v2.md`, `ORDER5_ROUTE_C_v1.md`). Order-six model under RULES v6
rule 3; not an order-eight step.

Readings `1 ≤ b ≤ c ≤ d ≤ e` in units of the slowest, `R = 6t`. A reading `u` is in the way at `R` iff
`|uR − 6l| < 1` for an integer `l`; it exits at `(6l + 1)/u`. The slowest reading is clear on `[1, 5]` and in
the way on `(5, 7)`.

## 1. The proposed first step, and why it is withdrawn

The first step proposed for order six was the first-window theorem: a clear instant in `[1, 5)` for every
input, so that the slowest reading never sets a move. That is the slow window, which is [L] at orders three
(`place_B`), four (`slow_window_two`) and five (`R < 4`, E1064, E1065). **At order six it is false.**

**Witness [T exact].** Readings `1, 2, 615/212, 805/212, 996/199`. As an arrangement of positive integer
speeds: `1, 42189, 84377, 122386, 160196, 211153`, subject the runner of speed `1`
(differences `42188 · (1, 2, 615/212, 805/212, 996/199)`).

- The exact clear set on `[1, 8]` is the single interval `[7363/996, 6148/805]` (`order6_witness_v1.out`,
  computed from the zones alone, independently of the cascade code). So no instant in `[1, 7363/996)` is
  lonely, and the first lonely instant is `R = 7363/996 ≈ 7.393`, beyond the slowest reading's zone `(5, 7)`.
- The cascade from `R = 1` takes ten moves. Setters, in order: `e, d, c, e, b, e, c, d, 1, e`. The exits are
  `1393/996, 212/115, 1484/615, 2587/996, 7/2, 3781/996, 2756/615, 4028/805, 7, 7363/996`. The eighth exit is
  `d`'s at lap 3, `19/d = 4028/805 ≈ 5.0037`. It falls past `5` because `d = 805/212 < 19/5`. There the slowest
  reading is in the way and sets the move to `R = 7`; `e` sets the last move.
- Not only the point: [T exact, those 2,000 points] all 2,000 random rational neighbours within `10⁻⁵` per
  reading also have no clear instant in `[1, 5)`. The tree chamber containing the witness has inradius about
  `2 × 10⁻⁴` (float LP, §2).

**Why random sampling missed it.** The 20,000-input exact samples per order (`order6_window_sample_v1.out`)
show no move by the slowest reading at any order from 3 to 8. The largest inradius of a chamber found at order six in
which the slowest reading sets a move is about `4.9 × 10⁻⁴` in reciprocal coordinates (§2;
`order6_survey_2_4_v1.out` lists chambers by inradius, largest first); the witness's chamber has about
`2 × 10⁻⁴`. The sample's statement is a statement about the
sample. It does not bound the failing set at orders 7 and 8 either.

## 2. Where it fails: the actual-cascade tree at order six [T exact on the witnesses; float LP for the tree]

`order6_tree_explore_v1.py` is the order-five route C explorer with `5` replaced by `n` and four fast readings
(coordinates `X_i = 1/r_i`, so the tree lives in four dimensions). At `n = 5` it reproduces the order-five
count on `b ≤ 4` (69 states). Boxes: `b ∈ [b₀, b₁]`, each reading at most twice the previous one.
Words are written with `x, y, z, w` for `b, c, d, e`. `order6_survey_v1.py` keeps a terminal chamber when its supremum landing is `≥ 5`, finds an interior point by
LP, and checks a rational point there with the exact clear set.

| box | states | terminal chambers | chambers where the slowest sets a move | sup landing there (float) |
|---|---:|---:|---:|---:|
| `1 ≤ b ≤ 2` | 78 | 72 | 1 | 7.40 |
| `2 ≤ b ≤ 4` | 2,653 | 2,519 | 233 | 8.64 |
| `4 ≤ b ≤ 8` | 10,117 | 10,741 | 0 | — |

Other terminal chambers reach `R = 5` only at their boundary (landing below `5` inside): 3 and 35 in the first
two boxes. In every failing chamber found, the slowest reading sets exactly one move, the move to `R = 7`, and
the landing is below `R = 11`, the end of the slowest reading's second band. Every failing word found has
the form "a long run of `b, c, d, e` setters, then `1`, then a short tail".

Not surveyed: boxes with a ratio above `2` between consecutive readings, and `b > 8`. Outputs:
`order6_survey_{1_2,2_4,4_8}_v1.out` (the `4_8` run used the scratch version of the script before the
"genuine" summary line was added; it found no failing chamber, so that line has nothing to report).

## 3. Rule 10

(i) **Feature: both φ(6) anchors are blocked.** At the AP end subject (readings `1, 2, 3, 4, 5`) the only
clear instants in `[1, 5]` are the two unit classes `R = 1` and `R = 5` (§5). At the witness, `e > 5` puts
`R = 1` in `e`'s first zone, and the shifted second anchor `R = 25/e = 4975/996` (where `eR = 25`, `e`'s exit)
lies in `d`'s third zone: `dR ≈ 18.97 < 19`, that is `d < 19e/25`. [T exact] (`order6_near_ap_v1.out`.)
Across the order-six tree [T exact at one rational point per chamber, 234 chambers, `order6_anchor_test_v1.out`]:
at the representative point of each chamber where the slowest reading sets a move, `e ∈ (5, 7)` blocks `R = 1` (in 3 of them `d` does as
well), and `R = 25/e` lies in `[1, 5)` and is blocked — by `b` at lap 2 in 158, by `b` and `d` in 59, by `c` at
lap 3 in 10, by `d` at lap 3 in 7. The representatives lie up to `1.56` from `(1, 2, 3, 4, 5)` in some reading,
so the feature is the two blocked anchors, not nearness to the AP. That both anchors are blocked is necessary
on these 234 points; it is not claimed to be sufficient. The cascade's view of the same witness: the run of
exits through `[1, 5)` meets no clear instant, and `d`'s lap-3 exit `19/d` overshoots `5` (`d < 19/5`). (ii) **What forces it** [T exact, the witness only]: the
zones of `b, c, d, e` cover `[1, 5)`, and the slowest reading's zone `(5, 7)` follows; the clear set on `[1, 8]`
is one interval, `[7363/996, 6148/805]`. Why the cover closes up once both anchors are blocked is not
derived. (iii) **Mechanism.** Different from orders three to five, where the slow window is [L].
At order five the same overshoot is ruled out by E1064's theorem; which inequality does that at five and fails
at six is not identified.

## 4. Consequence for the order-six programme

- The first-window theorem `R ∈ [1, 5)` is refuted; it is not a target.
- Candidate target [conjecture, from §2 only]: a clear instant in `[1, 11)` for every input, that is, the
  slowest reading sets at most one move. Untested outside the surveyed boxes.
- `ORDER5_DISPLACEMENT_v14.md` §7 calls the slow window the window form of cone coverage at order five. That
  form does not carry to order six. Whether a window form exists at order eight is open; the order-eight
  sample shows nothing, and §1 shows why that is not evidence.

## 5. The colleague's note, and the cone `e ≥ 5d` in Lean

Source: owner relay 2026-12-13, "Order-six from order five — a lifted interval, the AP obstruction, and open
cascade branches" (dated 12 December 2026). Read as data; each claim checked separately.

- **Margin lift (note §2), any `n`** [P]. If `R_n ∈ [1, n−1)` clears `n−1` readings with maximum `M` at
  threshold `1/n`, the whole interval `|R − (n+1)R_n/n| ≤ 1/(nM)` clears them at threshold `1/(n+1)`, and
  lies in `[1, n)`. Checked on paper; not in Lean for general `n`.
- **Order six, `e ≥ 5d`** [L]. `LRC/Spec/OrderSixLiftN.lean`, namespace `LRC.SpecN.OrderSixLift`:
  - `lift_band`: the lift at `n = 5`, one reading at a time;
  - `exists_clear_before_six`: an interval of length `≥ 2/e` holds an `e`-clear instant;
  - `six_high_fast`: for real `1 ≤ b ≤ c ≤ d` and `5d ≤ e`, some `R ∈ [1, 5)` has `{1, b, c, d, e}` lonely
    at `R/6`;
  - `six_high_fast_landed` (`Landed6`, via `landed6_of_clear`): there the cascade from `t = 1/6` is fixed below `t = 5/6`, lonely, and no
    positive lonely instant precedes it.
  The order-five premise is `landed_sorted` (route C, E1065), named as an explicit dependency.
  `lake build LonelyRunner.LRC.Spec.OrderSixLiftN`: 2590 jobs, success. `#print axioms` on eight
  theorems (with `landed6_of_clear`, `six_near_ap`, `six_near_ap_landed` below): `[propext, Classical.choice, Quot.sound]` (`order6_lift_axioms_v1.out`). No `sorry`.
- **AP obstruction (note §3)** [T exact] (`order6_ap_quartet_v1.out`). At readings `1, 2, 3, 4, 5` the joint
  clear set of the first four on `[1, 5]` is `[1, 5/4], [7/3, 5/2], [7/2, 11/3], [19/4, 5]`, longest `1/4`,
  against a zone of `5` of width `2/5`. All five are clear on `[1, 5]` only at `R = 1` and `R = 5`.
- **Near-AP anchor lemma (second version of the note, §4)** [L]. `six_near_ap`: on the box
  `9/5 ≤ b ≤ 11/5`, `14/5 ≤ c ≤ 16/5`, `39/10 ≤ d ≤ 41/10`, `49/10 ≤ e ≤ 51/10`, `R = 1` is clear if `e ≤ 5`
  and `R = 25/e` is clear if `e > 5`; `six_near_ap_landed`: the landing is below `R = 5` at the first lonely
  time. Also checked on a 4,459-point rational grid of the box (`order6_near_ap_v1.out`). The witness of §1
  has `b = 2`, `c ≈ 2.90`, `e ≈ 5.005` inside the box and `d ≈ 3.797` below `39/10`; the box's bound on `d`
  is what keeps `25/e` clear of `d`, and the witness sits on the other side of `d = 19e/25`.
- **Nine-move slice (note §4)**. Readings `1, 2, 3, 4, e`, `5 < e ≤ 51/10`: the cascade's blocker sets, in
  order, are `{e}, {d}, {c}, {e}, {b}, {e}, {c}, {d}, {e}`, then fixed at `R = 25/e` [T exact on the whole interval,
  `order6_slice_proof_v1.out`: each state is `A` or `A/e`, so each phase is a constant, `Ae` or `A/e` and
  monotone in `e`; its range over `(5, 51/10]` is fixed by its value at `51/10` and its limit at `5`, and every
  reading at every state is in one open zone or one closed band throughout. Also at 102 rational values of `e`,
  `order6_near_ap_v1.out`]. At `e = 5` the landing is `R = 1`; as `e` decreases to `5` it tends to `5`.
- **Note §4 (§5 in the second version)**: it says the residual `d ≤ e < 5d` should not be given the target `R < 5` before a witness.
  §1's witness has `e/d = 211152/160195 ≈ 1.318`, in that residual, and refutes the target.

So in the window `[1, 5)` the slow window holds on `e ≥ 5d` and on the near-AP box [L], and fails on part of
`e < 5d` [T exact]. Both notes (12 December 2026; the second adds §4) are read as data.

## 6. Open

- Survey the remaining boxes (ratios above `2`, `b > 8`) and bound the failing set inside `e < 5d`.
- Derive the cover in §3(ii) from inequalities on the readings: does blocking both φ(6) anchors force it.
- The φ(n) anchor count at the other orders (four at order five, four at order eight) against where the slow
  window holds; not examined.
- Test the candidate target `[1, 11)` (§4).
- Decide the order-six target (owner).
