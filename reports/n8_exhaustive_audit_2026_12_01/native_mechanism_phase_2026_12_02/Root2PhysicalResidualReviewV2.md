# Independent review: Root2 physical and saved-cell join V2

Rules: 1, 7, 8, 13, 15, 16, 18, 20, 22.

## Reviewed artifacts and accepted checks

- `Root2PhysicalConsumerDec4V2.lean`, source SHA-256 `b1175a10db64f67c6e9ecc2714f549fb19964f009b40552acda29e308400cef3`; check `Root2PhysicalConsumerDec4V2.check_v1.json`: exit 0, theorem `root2_physical_isolation_of_normalized`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- `Root2ResidualJoinDec4V2.lean`, source SHA-256 `3295dc66e2be9a3f76aab11dfc39ed474e8f2e89caf665cfa41dbe566ccfb92e`; check `Root2ResidualJoinDec4V2.check_v1.json`: exit 0; four printed declarations, each with only the standard three axioms.
- Root proof dependency: accepted `Root2NativeSeedRouteDec4V24.root2_native_cascade_fixes`; closed domain type is defined in `Root2NativeSeedRouteDec4V2.Root2Domain`. V2 explicitly opens both namespaces, correcting the V1 visibility error.

## Independent findings

The physical theorem composes the accepted closed-domain cascade result with `Root1PhysicalTransportDec4V1`. It keeps `IsArrangement`, `IsDmin`, and exact normalized-image equality as explicit inputs, and returns normalized and physical isolation results at the stated rescaled time. It asserts no universal physical-membership or normalization claim. The `[PROVISIONAL: counting tool]` tag on the cascade point converter is retained.

The residual join encodes the seven saved parent-ordinal-2 rows as open rational boxes intersected with strict coordinate order. I compared each Lean interval with the exact denominator-16 row in `Root2ResidualJoinDec4V2.json`; all seven boundaries and the strict/open conventions match. The parent is `(2,2,4,6,7,25)`, with `g 0 = 1`; each open box plus strict order implies the closed `Root2Domain`. The cascade and physical theorems then apply to each row through that domain implication. No cell boundary face is added, and the physical hypotheses remain explicit.

## Scope

This is a checked join for the seven recorded open sorted cells of this one saved parent and its conditional physical consumer. It is not a claim that these cells cover the whole physical domain, that every arrangement normalizes into them, or that the whole n=8 proof is complete. The JSON report still contains an earlier “awaiting compilation” status string; the accepted V2 check records above are the status evidence, and I have not edited that metadata.
