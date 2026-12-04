from pathlib import Path
import re,json,hashlib,datetime,sqlite3,importlib.util
R=Path('/Users/trentpalelei/Desktop/Math Ex');P=R/'reports/n8_exhaustive_audit_2026_12_01'
sp=importlib.util.spec_from_file_location('inv',P/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
con=sqlite3.connect('file:'+str(P/'audit.sqlite')+'?mode=ro',uri=True);baseline=dict(con.execute('select path,sha256 from files'));con.close()
replay=json.loads((P/'batch4_initial_replay_snapshot_v1.json').read_text())
files={
'LonelyRunnerFresh/Fresh/Framework.lean':['IsArrangement','IsDmin','LonelyRunnerEight'],
'LonelyRunnerFresh/Fresh/FilterAssemblyPerBoxV2.lean':['M4BoxNoCarvePinned','ChainBoxSoundPinned','filterAssemblyPerBoxPinned'],
'LonelyRunnerFresh/Fresh/M4ZoneFinal.lean':['allC_ok','trip_eq','m4BoxNoCarvePinned_proved'],
'LonelyRunnerFresh/Fresh/ChainZoneFinal.lean':['chainBoxSoundPinned_proved'],
'LonelyRunnerFresh/Fresh/BandAssembly6.lean':['filterAssembly_of_bandData6','lonelyRunnerEight_of_band_tail6'],
'LonelyRunnerFresh/Fresh/BandAssemblyReduced.lean':['lonelyRunnerEight_of_band_tail'],
'LonelyRunnerFresh/Fresh/BandNoCarve.lean':['BandRange','BandClearPoint','AvoidsZonesAtOne','BandCertData','clearPoint_of_bandCert'],
'LonelyRunnerFresh/Fresh/BandCertDataExt.lean':['BandSideWindowV','BandCertData6','clearPoint_of_sideWindowV','clearPoint_of_bandCert6','outsideBelow17_of_bandData6'],
'LonelyRunnerFresh/Fresh/BandComp.lean':['BandSorted','bandSideWindowV_perm_fix0','bandRange_max_in_bands','bandPinch_g_of_sortedCover','bandSideWindowV_g_of_sortedCover','bandCertData6S_of_tranches','bandCertData6_of_tranches','lonelyRunnerEight_of_trancheSlots'],
'LonelyRunnerFresh/Fresh/SortPerm7.lean':['exists_perm_sorted','hSort_discharged'],
'LonelyRunnerFresh/Fresh/Band1723Tranche.lean':['h1723_discharged'],
'LonelyRunnerFresh/Fresh/BandWin2529Grand.lean':['bandWin2529_slot'],
'LonelyRunnerFresh/Fresh/TailDispatchRebuilt.lean':['TailDispatchSlots','tailAbove51_of_dispatch','tailBelow17_rebuilt'],
'LonelyRunnerFresh/Fresh/TailSlowWidthKernel.lean':['allSlicesCap17','allSlicesCap51','bandClearPoint_of_slow_cap17_kernel','bandClearPoint_of_slow_cap51_kernel'],
'LonelyRunnerFresh/Fresh/TailTwoFastKernel.lean':['bandClearPoint_of_twoFast_kernel','bandClearPoint_of_threeFast_kernel','bandClearPoint_above51_of_retained_residual_kernel'],
'LonelyRunnerFresh/Fresh/TailStrip49Kernel.lean':['allSlices','cells_kernel','tailStrip49_lands','tailBelow17_of_above51'],
'LonelyRunnerFresh/Fresh/FilterAssembly.lean':['TailBelow17','cascadeLandsBelow17_of_clearPoint'],
'LonelyRunnerFresh/Fresh/KTaxonomy.lean':['arrangement_classified'],
'LonelyRunnerFresh/Fresh/Localisation.lean':['exists_opening_of_lonely','localisation'],
'LonelyRunnerFresh/Fresh/LandingGeneral.lean':['landing_general'],
'LonelyRunnerFresh/Fresh/LandingArrangement.lean':['landing_arrangement'],
'LonelyRunnerFresh/Fresh/LocalDisplacement.lean':['LDC','landing_general_ldc','ldc_of_wide','ldc_of_pair'],
'LonelyRunnerFresh/Fresh/LandingPath.lean':['landing_arrangement_ldc','isoSet_nbhd_of_ldc'],
'LonelyRunnerFresh/Fresh/PathForm.lean':['displacementPath_imp_lonelyRunnerEight','displacementPath_iff'],
'LonelyRunnerFresh/Fresh/LeftClosedAlone.lean':['leftClosed_imp_lre','lre_iff_leftClosed'],
'experiments/n8/obligation_audit_2026_11_11/BandCertSemantics.lean':['bandCertData_iff_clear'],
'docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/FiniteRelations.lean':['arrangement_cascade_or_exact_relation','lonelyRunnerEight_iff_exact_types','windows_iff_bounded_types'],
'docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/ExactFourReduction.lean':['positive_clear_or_exact_four_kernel','lonelyRunnerEight_iff_exact_four_kernels'],
'docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/ExactClassicalBridge.lean':['classical_eight_of_finite_integer_profiles','classical_eight_of_finite_certificates'],
'reports/n8_exhaustive_audit_2026_12_01/historical_route_candidates_v1/7d9c2d62cc181142b719504d146bc1c1c0708fe1.lean':['StrictSixPrefix','complete_tail_dispatch'],
'reports/n8_exhaustive_audit_2026_12_01/historical_route_candidates_v1/2f601c53416496958d4770fde3ba27a33d492bc1.lean':['TailResidual','tail_obligations_suffice','complete_tail_dispatch_of_prefix'],
'reports/n8_exhaustive_audit_2026_12_01/historical_route_candidates_v1/d2ee88c7ce14347810e400f66a08c0ad3ffbdced.lean':['BandClearSorted','bandClearPoint_of_sorted','lonelyRunnerEight_of_bandClear_tail']}
pat=re.compile(r"(?m)^(?:(?:private|noncomputable|protected)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev)\s+([\w.']+)")
sources=[]
for rel,wanted in files.items():
 p=R/rel;t=p.read_text();masked,errors=inv.mask_lean(t);ms=list(pat.finditer(masked));decls=[]
 for i,m in enumerate(ms):
  if m.group(1) not in wanted:continue
  end=ms[i+1].start() if i+1<len(ms) else len(t);span=t[m.start():end];clean=masked[m.start():end];cut=clean.find(':=')
  decls.append({'name':m.group(1),'line':t.count('\n',0,m.start())+1,'statement':span[:cut].strip() if cut>=0 else span,'source_body_excerpt':span})
 sha=hashlib.sha256(p.read_bytes()).hexdigest();module='Fresh.'+p.stem if rel.startswith('LonelyRunnerFresh/Fresh/') else None
 sources.append({'path':str(p),'sha256':sha,'baseline_sha256':baseline.get(str(p)),'matches_census':baseline.get(str(p))==sha if str(p) in baseline else None,'module':module,'replay_at_batch4_start':replay['modules'].get(module,{}).get('status','not_recorded') if module else 'not_recorded_on_current_Fresh_surface','replay_source_sha256':replay['modules'].get(module,{}).get('source_sha256') if module else None,'namespace_open_variable_include_context':[{'line':n,'source':s} for n,s in enumerate(t.splitlines(),1) if re.match(r'^(namespace |open |variable |include |section )',s)],'declarations':decls,'requested_names_not_found':sorted(set(wanted)-{d['name'] for d in decls}),'lexical_errors':errors})
out={'rules':[13,17,18,20,22],'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'Current source body reinspection plus prior audited source snapshots; statements are source excerpts, not elaborated dependency proof. Replay status frozen to batch4_initial_replay_snapshot_v1.json.','replay_snapshot_sha256':hashlib.sha256((P/'batch4_initial_replay_snapshot_v1.json').read_bytes()).hexdigest(),'trust_boundary':replay['trust_boundary'],'sources':sources}
(P/'batch4_integration_source_evidence_v1.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print('Sources',len(sources),'declarations',sum(len(s['declarations']) for s in sources));print('Missing names',[(Path(s['path']).name,s['requested_names_not_found']) for s in sources if s['requested_names_not_found']]);print('Baseline drift',[(s['path'],s['matches_census']) for s in sources if s['matches_census'] is False])
