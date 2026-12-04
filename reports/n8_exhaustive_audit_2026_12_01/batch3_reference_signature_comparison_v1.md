Rules: 13, 18, 20, 22.

# Reference checker signatures compared with current source

All 12 printed reference-artifact signatures match the current source statements by explicit inspection of binders, ordinary premises and conclusion. No additional section assumptions were found in the three current core files. This is an inspection result, not a definitional machine proof, proof-body comparison, identity of imported definitions, source/binary identity or clean source replay.

Root’s probe (`batch3_reference_core_probe_v2.json`) records 688 imported Fresh reference artifacts hashed before/after with no binary/source drift, 264 local declarations and 12 selected signatures; its scope remains reference artifacts. The comparison JSON preserves every full printed type, complete source statement, source hash/line, binder/premise/conclusion ledger and input-manifest hashes. I ran no compiler or evaluation.

## Per-signature comparison

[PROVISIONAL: covering] The existing covering conclusions retain this tag for audit purposes; no new route or covering theorem is proposed.

| Public declaration (namespace shortened) | Source line | Full ordinary-premise ledger, in order | Conclusion | Result |
|---|---:|---|---|---|
| TailStrip49.roots_cover | 341 | g0=1; Monotone g; g5≤51 | ∃a b c d e:Nat, 1≤a≤b≤c≤d≤e≤26 and inBox(root a b c d e) g | Match |
| TailStrip49.of_checkFirstWith | 362 | all26 checkFirstWith accept=true; g0=1; Monotone g; g5≤51; ∀box,accept box=true→inBox box g→P | P | Match |
| TailStrip49.bandClearPoint_of_check | 528 | all26 checkFirst=true; g0=1; Monotone g; 49≤g6; g6≤51 | BandClearPoint g | Match |
| TailStrip49.tailStrip49_lands_of_check | 564 | all26 checkFirst=true; IsArrangement v; IsDmin v k m; ∃d∈disparitySet v k,49m≤d; ∀d∈disparitySet v k,d≤51m | FilterSkeleton.CascadeLandsBelow17(disparitySet v k) m | Match |
| TailStrip49Cert.pairN_sound | 151 | pairCheckN box c d=true; inBox box g; g0=1 | CellPairFor g | Match |
| TailStrip49Cert.chunkOK_mem | 230 | chunkOK ts cs=true; (a,b,c,d,e)∈ts | RootOK a b c d e | Match |
| TailStrip49Cert.checkCode_sound | 301 | checkCode d box code=true | BoxOK box | Match |
| TailStrip49Cert.cells_of_slices | 370 | ∀a,1≤a→a≤26→∀t∈rootTuples a,BoxOK(rootOf t); g0=1; Monotone g; g5≤51 | CellPairFor g | Match |
| TailWidthCert.widthLeafOK_sound | 63 | 1≤cap; 0<den; inBox box g; g0=1; Monotone g; ∀i:Fin5,i.val<copies→g(coordinate i)=1; g5≤(cap:ℝ); widthLeafOK copies cap den box k=true | ∃L U:ℝ,InBandCell L U ∧1/(den:ℝ)≤U−L ∧∀j:Fin7,j≠6→∀R∈Icc L U,1/8≤distInt(gj*(R/8)) | Match |
| TailWidthCert.checkWCode_sound | 134 | 1≤cap; 0<den; checkWCode copies cap den d box code=true | WidthOK copies cap den box | Match |
| TailWidthCert.widthCells_of_slices | 234 | 1≤cap; 0<den; cap≤51; ∀a,1≤a→a≤26→∀t∈rootTuples a,WidthOK copies cap den(rootOf t); g0=1; Monotone g; ∀i:Fin5,i.val<copies→g(coordinate i)=1; g5≤(cap:ℝ) | ∃L U:ℝ,InBandCell L U ∧1/(den:ℝ)≤U−L ∧∀j:Fin7,j≠6→∀R∈Icc L U,1/8≤distInt(gj*(R/8)) | Match |
| TailWidthCert.bandClearPoint_of_retained_cell | 249 | 0<den; InBandCell L U; 1/(den:ℝ)≤U−L; ∀j:Fin7,j≠6→∀R∈Icc L U,1/8≤distInt(gj*(R/8)); 2*(den:ℝ)≤g6 | BandClearPoint g | Match |

## Context, notation and complete assumptions

The source namespaces and open directives resolve exactly to the qualified names printed by the artifact. The three files contain no `variable`, `include` or `section` declarations that could add ambient parameters. The JSON includes implicit versus explicit binders and their dependent placement; it does not merely compare theorem names. Source `Nat` prints as `ℕ`; `i.val` prints as `↑i`; natural cap/den values acquire the displayed real coercions. `Icc`, `distInt` and the landing predicate resolve to `Set.Icc`, `Fresh.distInt` and `Fresh.FilterSkeleton.CascadeLandsBelow17`. Named hypotheses print as implication arrows. These presentation changes add or remove no ordinary premise.

Named predicates in this table remain named in both the source signature and printed type. Their current-source meanings were inspected in the semantic report: IsArrangement requires positive injective speeds (Framework:32); IsDmin is the least disparity (Framework:46); BandClearPoint is a clear normalized point in the first two allowed bands (BandNoCarve:37); CellPairFor is the slow-clear two-cell/non-simultaneous-blocking property (Cover:222); BoxOK universally quantifies in-box pinned readings (Cert:275); RootOK is existence of an accepted CertL (Cert:211); WidthOK carries in-box/pin/monotonicity/padding/cap inputs to a retained slow-clear cell (Width:43). The signature comparison does not establish that the artifact’s versions of all those definitions equal current definitions.

The artifact reports exactly `propext`, `Quot.sound`, `Classical.choice` for 11 selected declarations, and `propext`, `Quot.sound` for chunkOK_mem. These are reported artifact axiom dependencies, not a replacement for ordinary-premise inspection or a claim about fresh source axiom checks. The differing list is not a signature mismatch: axioms used by the proof do not appear as extra theorem arguments. Root owns the separate dependency analysis.

No mismatch or unexplained exceptional signature was found among these 12 selected declarations. Concrete all-slice acceptance remains an ordinary premise where printed, and none of these comparisons upgrades reference inspection to a completed current-source build.
