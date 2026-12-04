# Rules review — reference compiled-declaration inspection

Rules: 13, 18, 20. Approved within the batch 3 existing-binary inspection boundary.

- After the clean replay prefix stops, root may inspect selected public checker-core declaration types, axioms and local proof dependency closure from reference compiled artifacts, with one compiler and a 180-second limit.
- Label outputs as reference compiled declarations, not current-source replay. Record actual import paths, toolchain/external trust boundary and all reference artifact hashes before/after, or use a stable copied snapshot. Record any observed change.
- Findings establish dependency relationships for those compiled artifacts. Compare selected signatures against current source before attributing statements to current source; no binary/source identity follows from matching names or timestamps.
- Reference imported modules do not increment clean-replay checked counts. Preserve any failed helper/timeout evidence. Semantic auditor may supply source target names and premises without evaluation.
