# Root1 actual U-branch closure review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Checked evidence

`Root1UClosureDec4V4.lean` matches source SHA-256 `af1ff0751b90dbfd2217e6d6deccd6d8d77637a354ad6d393853dfe4e5ce8ef5`; the check exits 0 and prints four theorem footprints, all with only the standard `propext`, `Classical.choice`, and `Quot.sound`. Its acceptance record binds the accepted dependency sources and outputs.

## Review and scope

`actual_U_branch_fixes_from_Y` follows the actual Y→U branch. It separates x1 active at U (paid Y→U→V1 terminal), x1 clear with x2 clear at U (U fixed), and x1 clear with x2 active at U (actual U→V2). At V2, the x1 band and both equality faces are handled exactly: the strict band produces the actual x1 opening, and outside it V2 is fixed. The fresh landing result is used only in the strict active branch. No window premise or unproved U clearance is supplied.

The wrapper removes only YTailOK’s U clause. If the actual U antecedent holds, it uses the branch result above. If it is false, that clause follows vacuously and the accepted pruned P→F→N consumer chain applies. The X assembly preserves the actual X selector’s X5/Z/W cases and invokes the remaining first two Y-tail clauses only for a YEntry branch; the Z and W fixed alternatives remain paid.

This is a conditional Root1 consumer improvement under the first two Y-tail clauses. It does not claim that those premises hold universally, nor does it close Root1 or the n=8 proof.
