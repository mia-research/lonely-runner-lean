# Fresh f at C, c clear at E — exact gap consequence

Status: report-only algebra draft; root owns any Lean check. No trajectory or population was run.

Let `C` be c's own opening, `D` b's next opening, `E` f's own opening, and `F` b's next opening after E. Assume the actual incoming branch has `3c < b`, b remains active at E after its D return, b is the actual E→F selector, and c is active at F. The relevant strict event-gap bounds are:

- `b(E−D) > 3/4`, from b having returned at D and still being active at E;
- `f(E−D) < 1/4`, since E is f's own opening after f was active at D;
- `c(F−C) > 3/4`, from c's own opening at C and c's activity at F (the phase argument permits intervening laps);
- `c(D−C) < 1/12`, since `b(D−C) < 1/4` and `3c < b`;
- `c(F−E) < 1/12`, since `b(F−E) < 1/4` and `3c < b`.

The first two inequalities give `3f < b`. The last three give
`c(E−D) = c(F−C) − c(D−C) − c(F−E) > 7/12`; comparing with `f(E−D) < 1/4` yields `7f < 3c < b`. This replaces the unavailable `8f < 3c` on this origin branch. It is a necessary consequence of the stated event facts, not yet an independently checked Lean theorem.

Potential application: the existing `b_selected_at_E_forces_outsider` and `c_selected_intervene_or_resolve` results require the stronger `8f < 3c` because they derive f-clearance from it. In this branch f's clearance at F and at any immediate b-return can instead follow directly from `7f < 3c < b`: each b-opening gap contributes less than `3/28` to f's phase, and the c-opening gap from E to F contributes less than `3/28`. A fresh selector theorem still needs to combine these facts with the exact max/tie cases and prove clearance at the actual later endpoint; no existing paid theorem has been shown to consume these weaker guards yet. Thus no outsider or whole-branch closure is claimed here.
