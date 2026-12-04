# Single-parent cascade composition, version 1

This report-only Lean draft composes the exact cascade for the stored parent
with coefficient vector `(1,x1,x2,x3,x4,x5,x6)` in its recorded box. The
final theorem in `Parent2529CascadeCompositionV1.lean` assumes only that
parent box and concludes native `CascadeFixes` at physical time `1/8`.

The case tree follows the actual deterministic cascade. If `x5=7`, the
initial point is fixed. Otherwise the first move is to `9/x5`. There, an
`x4` blocker moves to `9/x4`; when it is clear, a top-coordinate blocker
moves to `33/x6`; if neither blocks, the point is fixed. At `33/x6`, an
`x4` blocker moves to `9/x4`, and otherwise that point is fixed. At either
arrival at `9/x4`, the only possible remaining blocker is the top coordinate:
inside its open `(39,41)` phase it moves to `41/x6`, which is terminal; outside
that phase, `9/x4` is fixed.

The proof imports the separately reviewed start, phase/move, `x4` landing,
terminal, and finite sequence-composition modules. Boundary cases use the
closed complement of each open blocking interval. The x3 blocker at either
`9/x4` landing is excluded by the parent correlations already proved in the
imported modules. There is no added movement budget or generic theorem.

This conclusion concerns this one saved parent domain. It does not claim that
the emitted geometry or all of the [25,29) population has been closed. Root
owns compilation and independent review; this draft has not been compiled by
its author.
