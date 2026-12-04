# Claude Root1 rolling-chain review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Frozen source and accepted checks

The source hashes below match their individual check records. All records show
exit code 0, and every printed theorem footprint contains only
`propext`, `Classical.choice`, and `Quot.sound`.

| Module | Source SHA256 | Checked declarations |
|---|---|---:|
| `ClaudeRoot1RollingDec3V2PhaseV1.lean` | `7279043946b853e8820281dd978b0a4e49587000e5d8961705ecaaf11bb10fe1` | 11 |
| `ClaudeRoot1RollingDec3V1LandingV1.lean` | `11237b77e393550ba5f61d725d9fd02d14f3bf2040de661df190ea9d322196b2` | 9 |
| `ClaudeRoot1RollingDec3V2SelectV2.lean` | `e38b0b4d1212a01ba58e50a07cbae968328035f37c2729efd4496c3b36a20aa3` | 5 |
| `ClaudeRoot1RollingDec3ComposeV3.lean` | `beefe86b2037362c4bfed697dba2139d20bcee5dc59fc635afb940610e3d8579` | 5 |

The source imports and check dependency hashes bind these modules in the order
Phase → Landing → SelectV2 → ComposeV3. `ClaudeRoot1RollingDec3CheckV1.py`
contains 22 exact `Fraction` comparisons; the root check record reports exit
0 and `ALL PASS`. That is a separate arithmetic check, not 22 theorem
declarations. The four Lean modules contain 30 checked declarations total.
SelectV1 is a preserved failed check and receives no credit: its ambiguous
`not_imp.mp` check had `sorryAx`. ComposeV1 is a preserved uncompiled draft;
no check record was produced for it. ComposeV2 was documentation-only, and
ComposeV3 is the accepted successor importing SelectV2. ComposeV3's comment correctly
says `YTailOKR → YTailOKN` and explicitly does not claim strictness.

## Independent math and cascade-frame review

The path is the actual slow Y-return branch: `17*g1 ≤ 7*g5` and
`7*g5 < 17*g2`, so `x1` is clear at Y and `x2` is blocked. The accepted
`rn_Y_move_to_V2` reaches `V2=9/g2`; the `x3` clearance fact is reused at
`g2`, where its return premise holds. At V2 the only possible blockers are
`x1`, `x4`, and `x6`, with exact bands B1, B4, and B6. Their selector
partition uses only active candidates; non-strict comparisons retain ties.
Each selected branch is proved by an actual `IsMove` maximum argument.
If none of the three bands holds, the V2 clear theorem fixes the step.

For the `B1` branch, `x1` was clear at Y and is recaptured at V2. The new
landing is `V1=9/g1`; it does not rely on the distinct branch where `x1`
returns at Y. V1's possible blocker windows are explicitly enumerated in
`V1Clear`; `rv_V1_step_fixed` proves a fixed step when those windows are
absent. For the `B4` and `B6` branches, `V2TailOK` still assumes a
`CascadeFixes` result at the respective later endpoint. The V1 branch still
assumes `V1Clear`. These are downstream applicability/clearance obligations,
not proved landings in this chain.

## Composition and limits

The composed `YTailOKN` replaces the old V2-clearance branch with the
branch-sensitive `V2TailOK`; it retains the V1-clearance and U-clearance
branches. `rv_tailN_of_R` proves the non-strict implication
`YTailOKR → YTailOKN`: when the old V2 clearance holds, none of B1/B4/B6
can be active, so V2 is already fixed. This establishes containment of
premises only; it does not establish a strict extension or show that
`YTailOKN` holds on any additional domain.

The Root1 theorem remains conditional on
`ReachesX → ¬XClear → YEntry → YTailOKN`. It does not close the remaining
direct/W Y-tail cases, prove the V1/X4/X6 downstream clearance premises,
or give whole-family or universal n=8 closure. This is a native actual-step
continuation, not a coverage, clock-floor, cap, or termination argument.

The earlier `ClaudeRoot1RollingDec3ReportV1.md` is a draft, not the source of
acceptance. Its “23 rows” description is inaccurate: the exact checker has
22 comparison rows. Its historical strictness comment is superseded by the
checked ComposeV3 wording above; this review makes no strict-extension claim.
