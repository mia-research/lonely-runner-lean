# Batch 2: landing premises, local forcing and certificate semantics

Rules: 1, 8, 13, 15, 17, 18, 20, 22. Source audit, 1 December 2026. No generator execution, builds, active proof edits or commits by this agent. Root's existing isolated replay records mark LandingRule, Localisation, WindowFirstOrder, WindowGeneral and LandingCert checked with source hashes matching this review; their rebuilt local dependencies and pinned external-package trust boundary remain as recorded in isolated_replay.json. The 30,088 generated instances have source-domain/template dispositions here, not30,088 new kernel replay results.

The generated landing instances prove substantial local existence and location laws: on their exact continuous speed neighbourhoods, they obtain a first isolation without asking the caller to supply one. In contrast, the experimental BandCertSemantics equivalence repackages a supplied semantic clear point as schema data in its reverse direction. These are different proof roles.

## Ordinary premises and what is paid

| Layer | Inputs still supplied by its caller | What its actual proof supplies |
|---|---|---|
| LandingRule.landing_rule (`LandingRule.lean:28–42`) | Linearly ordered component index; separated ordered windows hsep; within-window max/min equivalence hwin; locality hcov; alive exit inside its window hmxw; an alive component c0 and proof every earlier component is dead. | Its largest exit is lonely and no lonely instant is earlier. There is no finite-index or positive-time assumption in this abstract theorem unless built into the lonely predicate. [PROVISIONAL: covering] at hcov. |
| LandingRule.landing_isLeast (`:45–53`) | Same inputs. | The same conclusion expressed as IsLeast. landing_nonvacuous (`:56–60`) instantiates a one-window example; it is not an arbitrary arrangement proof. |
| WindowGeneral.window_iff_maxminP (`WindowGeneral.lean:128–152`) | Positive bounded baseline readings1≤p≤P; closeness of x; component bounds/margin/lap cutoff; classification of each baseline zone; exact nonempty exit/entry clusters; time inside the enlarged window. | Exact clearance iff largest perturbed exit≤t≤least perturbed entry. The actual phases, not sampled window pictures, enter this equivalence. |
| LandingCert.landing_cert (`LandingCert.lean:35–165`) | The finite baseline/cluster hypotheses above; window separation and horizon; hcov outside enlarged windows; a component cw of baseline width at leastδcw/2. | Exit/entry perturbations are withinδ/4; this forces cw alive. The proof selects the least alive component, invokes LandingRule, and proves its exit is the least **positive** isolated time globally. [PROVISIONAL: covering] at hcov. |
| LandingCert.landing_cert_alive (`:179–304`) | Same structural, radius and hcov inputs; replaces the positive-width component input by supplied `∃ c, Alive ... c`. | Selects the first alive component and proves the same global least-positive-time conclusion. The generic theorem does not prove its hex input. |
| Generated namespace.inst and inst_arr | inst receives only reading closeness/radius. inst_arr receives only speed closeness/radius. | Their local hp/hcls/cluster/separation/horizon/zone-chain lemmas discharge the generic structural and hcov inputs. A locally verified wide component or the local hexl pair proof discharges existence. Caller does not owe hcov, aliveness or an isolation witness. |

The LandingCert radius conditions include `8*(Z0 c+1)*ε≤δc`, `δc≤1/(4P)`, `δc<ac`, `bc+δc≤Tc` and `(P+1)*Tc+1≤Z0c`. EX/EN membership must be **exactly** the baseline zones tied at the respective endpoints, including0≤z≤Z0. These ordinary theorem premises are not visible merely by printing axioms.

The least-time conclusion is genuinely global. hcov is only needed on(0,H]; the selected landing is at or belowH, so any isolated time beyondH is later automatically (`landing_cert:155–165`, alive variant`:294–304`). The result does not assert that its finite component list describes every later isolated component.

## Exact domains of every generated instance

`batch2_landing_instances_v1.jsonl` records **every one of the 30,088 instances** in the existing three-family ledger: declaration, path/line/hash, exact baseline speeds, subject, reader enumeration, rational speed/reading radii, component endpoints/margins, horizon, exact inst_arr statement, local constructor and coverage statement. `batch2_landing_instance_sources_v1.json` accounts for all 2,188 containing files; no source hash changed from census.

All 30,088 inst_arr headers have exactly this caller form:

`(v : Fin 8 → ℝ) (η : ℝ) (hη : η ≤ r) (hv : ∀ j, |v j - sv j| ≤ η)`.

There is no extra IsArrangement, order, hcov, supplied clear time or supplied alive-component parameter. For an actual application, hv forcesη≥0. The statement therefore holds throughout the closed coordinatewise speed ball of its recorded radiusr: chooseη=r, or any smaller radius satisfying hv. It produces some first alive component and IsLeast of `{t | 0<t ∧ IsolatedAt v subject t}` at that component's mxOf. It does **not** promise the same alive component or same setter throughout that ball.

The body first proves `| |v(sg i)−v k|−pr i |≤2η` with LandingCert.reading_dev (`:343–350`), applies inst at ε=2η, and transports clearance through iso_iff_readings (`:332–341`). The enumeration sg is proved to list exactly the seven non-subject runners. Source inspection checked every recorded baseline-reading identity and ε=2r relation. All 30,088 inst_arr bodies reduce to **one identical whitespace-normalised proof body after replacing the concrete subject index**. This is evidence for one uniform consumer mechanism; it does not replace compiling each generated local proof.

| Family | Instances | Speed radius range (exact) | Local wide-component constructor | Local alive-pair constructor |
|---|---:|---|---:|---:|
| Cert |1,024|1/61,440 to1/1,464|1,008|16|
| CertRR |5,262|1/62,720 to1/2,926|5,262|0|
| CertRS |23,802|1/92,160 to1/1,464|23,724|78|

The manifest records each individual radius, rather than assigning an entire family its maximum radius. Different namespace counts inside bundled files are preserved: file count is not instance count. The read-only extractor reported no header/shape/parser discrepancy across this bounded corpus.

For example, Cert.G000S3 (`Cert/G000S3.lean:125–139`) has baseline(1,2,3,4,5,6,7,8), subject index3, speed radius1/2048 and reading radius1/1024. It certifies a first isolated instant throughout that speed ball, determined by the largest exit in its sole component. The two tied baseline exit readers are the subject's speed neighbours, so the exit is the maximum of their perturbed opening times. This is a local forced displacement statement, not just evaluation at the baseline.

## The 94 point-component cases are understood

The 29,994 wide-constructor instances contain an actual component satisfying the stated width inequality. The other 94 instances each have four baseline components of zero width. Positive-width reasoning therefore cannot be substituted for their local existence proof.

All 94 local hexl proof bodies were additionally inspected and saved in `batch2_alive_pair_evidence_v1.json`. Each proves singleton exit/entry identities for components0 and3, with two readers whose baseline readings are1 and7. Writing their positive perturbed readings xi,xj, the identities are:

- component0: exit1/(8xi), entry7/(8xj);
- component3: exit49/(8xj), entry7/(8xi).

If xj≤7xi, component0 is alive. If7xi≤xj, component3 is alive. At least one inequality holds by the real order dichotomy; equality is allowed. Thus aliveness is forced even when all baseline components are points. The final theorem still chooses the **first** alive component; the existence of component3 does not assert that components1 or2 cannot be earlier alive components.

This accounts for the distinguishing feature, the forced witness and the mechanism comparison for all 94 cases. It is the same swapped singleton-pair mechanism in all 94, including the instances with different remaining baseline readings; the other readers' required clearance is supplied by their already stated and locally proved window classification. These are existing proofs, not a new search or a new population of exceptions. Source formula checks and the pair-reader identities had no discrepancies; their per-file kernel replay remains separate.

## Localisation and actual consumers

Localisation.exists_opening_of_lonely (`Localisation.lean:228–240`) takes an already supplied positive lonely time and chooses the latest of the readers' last openings, preserving all clearances between that opening and the supplied time. localisation (`:244–258`) proves the resulting opening formulation equivalent to Isolation. It does not independently create a lonely time; the generated landing proof's existence comes from wide/pair aliveness instead.

The baseline import graph identifies LandingCert and EndLanding as direct LandingRule importers. EndLanding (`EndLanding.lean:245–289`, section assumptions`:167–168`) proves the AP-end local first-isolation law with its own η≤1/8960 zone cover and paired alive windows. LandingCert additionally feeds five standalone example certificates and LandingArrangement/LandingPath. The latter two use reading_dev and iso_iff_readings; importing LandingCert does not establish that its landing_cert theorem is their load-bearing statement.

The arbitrary-real-baseline consumers already exist: LandingGeneral.landing_general (`LandingGeneral.lean:176–207`) gives a baseline-dependent positive radius and the first-isolation law **given** a suitable alive or positive-width baseline exit. Its cover_general invocation (`:241–242`) supplies the local covering law rather than leaving a generic hcov assumption. LandingArrangement.landing_arrangement (`LandingArrangement.lean:56`) applies the wide-exit version to positive ordered physical speeds. LocalDisplacement.landing_general_ldc (`LocalDisplacement.lean:56–80`) uses LDC's explicit all-relative-reading-orders aliveness condition. LandingPath.landing_arrangement_ldc (`LandingPath.lean:27`) and isoSet_nbhd_of_ldc (`:80`) then provide local isolation and path-neighbourhood conclusions **under LDC**. [PROVISIONAL: covering] for these existing covering-based consumers. Do not recreate the arbitrary-baseline local law, sorting, prefix transfer or affine transport already credited in the reuse map.

Conversely, the current Fresh source import ledger has **zero imports of Fresh.Cert.*, Fresh.CertRR.* or Fresh.CertRS.* from outside those families**. This is a scoped static dependency finding, not a declaration-level proof or a global assertion about every historical/experimental consumer. It means the inspected active assembly cannot be credited with consuming these30,088 results merely because the standalone files exist. Their exact local domains are now explicit for reconciliation with actual consumers. No new coverage programme is inferred.

## BandCertSemantics: semantic equivalence versus finite catalogue

The existing experimental theorem (`experiments/n8/obligation_audit_2026_11_11/BandCertSemantics.lean:8–23`) states:

`BandCertData ↔ ∀ g, BandRange g → BandClearPoint g`.

Forward direction applies existing clearPoint_of_bandCert. Reverse direction starts from a supplied semantic clear point s and its integer gap indices (`CarveExclusionCerts.clearAt_R_iff:95`). In W0 it constructs a FixedClearCert with **lo=hi=g**, R0=s and the selected gap indices. In W1 it directly supplies the BandW1 alternative. FixedClearCert's actual fields (`CarveExclusionCerts.lean:148–158`) are real-valued faces and R0; despite the descriptive comment saying rational, the type imposes no rationality or positive-width requirement.

This explains why the five-schema existential BandCertData proposition does not itself restrict g to a fixed enumerated finite catalogue. It allows a certificate chosen from an already given witness at a singleton box. The equivalence is useful semantic classification, not a new forced-existence argument or a discharge of its universal clear-point side. Actual finite recorded-box coverage theorems and actual soundness remain separate evidence. [PROVISIONAL: covering] for the existing band-wide claim. This experimental source was inspected; it was not recompiled by this agent, and no current controlled replay of that file is asserted here.

## Evidence and remaining checks

`batch2_landing_statement_manifest_v1.json` contains 12 source hashes and 42 targeted statements/body excerpts, with section variable/include context and quoted root replay records. `batch2_landing_import_consumers_v1.json` records the scoped import edges. The per-instance JSONL, instance summary, all-source hashes and94 pair proofs complement those ordinary-premise records. All analysis is exact rational/source arithmetic; no new arrangement experiment was run.

The results credit actual local forced existence without promoting it to arbitrary-arrangement exhaustion. The preceding batch's finite exact-relation/kernel/profile reductions and conditional append machinery remain credited; this batch does not declare them missing or propose duplicating them. Root's declaration dependency export and pending per-file replay determine which compiled consumers use which statements and whether each source proof checks in the isolated build. Neither a clean axiom footprint nor one common consumer template pays an ordinary global premise or every generated proof replay.
