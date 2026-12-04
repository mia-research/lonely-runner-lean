"""Scoped evidence consistency and delta admission bookkeeping; no proof acceptance promotion."""
from pathlib import Path
import json,sqlite3,hashlib,datetime
P=Path(__file__).resolve().parent
rd=lambda n:json.loads((P/n).read_text())
v=rd('batch7_verification_v1.json');d=rd('batch7_source_snapshot_delta_v1.json');part=rd('batch7_2941_partition_reconciliation_v1.json');face=rd('batch7_2941_face_expression_check_v1.json');pr=rd('batch7_reference_flags_probe_v2.json');sig=rd('batch7_reference_flags_statement_comparison_v1.json');m4=rd('batch7_m4_delta_source_admission_v2.json')
assert part['counts']==dict(stored_roots=4194,window_roots=3960,window_pieces=8395,source_piece_matches=8395,plane_roots=234,all_parent_points_sorted=4194,uncovered_window_roots=0,roots_with_interior_overlapping_pieces=0)
assert not part['issues'] and not part['baseline_drift'] and not part['read_run_drift']
assert face['count']==8395 and len(face['sources'])==33
assert face['primary_evidence_sha256']==hashlib.sha256((P/'batch7_2941_partition_reconciliation_v1.json').read_bytes()).hexdigest()
for x in pr['probes']:
 assert x['status']=='inspected_reference_artifact' and x['exit_code']==0
 assert not x['input_drift'] and not x['baseline_source_drift'] and not x['unhashed_actual'] and not x['expected_not_imported']
assert len(pr['probes'][0]['actual_surface_imports'])==696 and len(pr['probes'][1]['actual_surface_imports'])==9
assert sum(len(x['axiom_footprints']) for x in pr['probes'])==19
assert all('sorryAx' in ax['axioms'] for ax in pr['probes'][1]['axiom_footprints'])
ax=next(x for x in pr['probes'][0]['axiom_footprints'] if x['declaration']=='N8Audit_legacyM4CertSound_impossible');assert set(ax['axioms'])=={'propext','Classical.choice','Quot.sound'}
assert len(sig['statement_matches'])==18 and m4['separate_delta_source_count']==6
assert d['baseline_source_files']==23249 and not d['baseline_sources_removed'] and not d['baseline_sources_content_changed'] and not d['changed_during_read'] and not d['read_errors']
known={x['path']:x['sha256'] for x in rd('batch5_source_snapshot_delta_v1.json')['observed_additions']};same=[];pending=[]
c=sqlite3.connect(P/'audit.sqlite')
for row in d['observed_additions']:
 sameversion=known.get(row['path'])==row['sha256'];(same if sameversion else pending).append(row)
 c.execute('insert or replace into workitems values(?,?,?,?,?)',('scope_delta',row['path'],'source_admission_review','checked' if sameversion else 'queued','batch7_m4_delta_source_admission_v2.json; sourceonlyclassified, not frozenbaseline' if sameversion else 'batch7_source_snapshot_delta_v1.json; neweraddition/versionrequiresreview'))
 c.execute('insert or replace into workitems values(?,?,?,?,?)',('scope_delta',row['path'],'delta_clean_replay','queued','batch7_source_snapshot_delta_v1.json; outside23249baseline'))
c.commit();assert c.execute('select count(*) from files').fetchone()[0]==23249
counts=dict(c.execute("select status,count(*) from workitems where check_kind='clean_replay' group by status"));assert counts==v['baseline_replay_status_counts']
old=rd('batch5_band4143_data_delta_v1.json');data=Path(old['artifact']);b=data.read_bytes();saved=(P/'batch5_band4143_refined_baseline_prefix_v1.jsonl').read_bytes();assert len(saved)==old['baseline_bytes'] and hashlib.sha256(saved).hexdigest()==old['baseline_sha256'];assert b.startswith(saved)
result=dict(status='passed_scoped_consistency_checks',observed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),replay_verification='batch7_verification_v1.json',baseline_source_files=23249,baseline_sources_unchanged_at_snapshot=True,observed_source_additions=len(d['observed_additions']),same_six_semantically_classified_versions=len(same),new_or_changed_additions_pending_admission=len(pending),additions_pending= pending,source_admission_is_not_compiler_acceptance=True,baseline_replay_counts=counts,closed_stored_roots_accounted=4194,source_matched_pieces=8395,whole_face_statement_matches=8395,existing_plane_domains=234,reference_import_counts=[696,9],reference_named_footprints=19,manual_existing_signature_matches=18,derived_M4_refutation_standard_axioms_reference_only=True,legacy_RootAdm_refutation='source-level derivation only',live4143_data=dict(path=str(data),observed_bytes=len(b),observed_sha256=hashlib.sha256(b).hexdigest(),preserved_frozen_prefix=True,passBcompletion_inferred=False),active_audit_compiler_sessions=[],full_audit_complete=False,integration_implemented=False,boundary='Dated frozen-baseline/delta distinction; fixed4194population only, not arbitrary band tuples. Reference inspection and audit-only derivation not counted as fresh campaign source replay.')
f=P/'batch7_final_consistency_v1.json';assert not f.exists();f.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
