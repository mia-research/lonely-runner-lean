# Root1 Y → V2 → X4 review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Frozen sources and acceptance

The three source hashes match their individual accepted records:

| Module | Source SHA256 | Checked declarations |
|---|---|---:|
| `ClaudeRoot1X4RollingDec3PhaseV1.lean` | `5ba602ce98bbbb6e0e5d9fcc9f9dbd6b5a2db2d027bc52e2b5bf44a21968cde1` | 9 |
| `ClaudeRoot1X4RollingDec3MoveV1.lean` | `40e4b7cf9a85a3c5914bdef52890ded06950c5a3fdfed18c51d1b8bdfd8db8f4` | 7 |
| `ClaudeRoot1X4RollingDec3ComposeV1.lean` | `233835d903105eac0f51df10cdbd6f669f32b42ebeffa91b5346e36b6cda776c` | 4 |

All three checks exit 0, and all 20 printed theorem footprints contain only
`propext`, `Classical.choice`, and `Quot.sound`. The separate exact arithmetic
checker record reports exit 0 and 16 rational comparisons; it is not a
population or cascade run.

## Math and actual cascade state

The reviewed branch is the actual `Y→V2→X4` path: `17*g1≤7*g5` (x1 is clear
at Y), `7*g5<17*g2` (x2 is blocked at Y), and the V2 selector chooses
`X4=17/g4` under B4 and its actual max-comparison conditions. This does not
reuse the distinct old V1 branch that assumes x1 returned at Y.

At X4 the source derives the x3 clearance face `17*g3≤15*g4` from the actual
Y-entry case split; the Z-to-Y entry is excluded by the exact Root1 bounds
and the Y return condition. It identifies the only other possible active
readers as x1, x5, and x6, with their exact open windows and opening times.
When those windows are absent (`X4Clear`), `rx_X4_step_fixed` proves a fixed
step and `rx_X4_fixes` gives `CascadeFixes` at X4.

If x1 is active in its X4 window, `rx_x1_fresh` proves `9*g1≤7*g2`: x1 is a
fresh return after being clear at V2. The actual active-reader maximum
comparisons show that x1's opening `9/g1` is latest among the active x5/x6
candidates, with ties allowed. Thus `rx_X4_move_to_x1` proves the actual
`IsMove` from X4 to `9/g1`. Its subsequent landing remains a separate,
unproved premise in `rx_X4_fixes_via_x1`.

## Composition and remaining cases

The composed family replaces only the X4-selected `CascadeFixes` premise by
the inequality condition `X4Clear`, using `rx_X4_fixes`; it leaves the V1
clearance and X6 landing premises in place. It is conditional and does not
show that its new family condition holds beyond the old one or on any entire
saved cell.

Open exact continuations include the fresh x1 landing at `9/g1`, the selector
and landing when x5 or x6 blocks at X4 while x1 is clear, the X6-selected
landing, and the nonclear V1 branch. No old Y-return bound for x1 is assumed
at the new V1. No whole-Root1 or universal n=8 conclusion follows from these
modules. The result is an actual normalized cascade-step application; no
physical lift or global coverage argument is supplied here.
