"""Verify accepted evidence for the integrated remaining-work checkpoint.
No theorem generation, data sweeps, canonical audit mutation or proof replay.
"""
from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
A=P.parent
R=A.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=json.loads((P/'ROI_INTEGRATION_VERIFICATION_v1.json').read_text())
new=json.loads((P/'next_two_acceptance_verification_v2.json').read_text())
modules={r['module'] for r in old['modules']} | set(new['modules'])
assert len(modules)==16
allowed={'propext','Classical.choice','Quot.sound'}
checked={}
for module in sorted(modules|{'IntegratedNativeResultsV1'}):
    path=P/(module+'.check_v1.json');m=json.loads(path.read_text())
    assert m['exit_code']==0 and m['canonical_manifest_unchanged']
    for suffix,key in (('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')):
        assert sha(P/(module+suffix))==m[key],(module,key)
    axiom_rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", (P/(module+'.check_v1.log')).read_text())
    assert axiom_rows,module
    if 'axiom_rows' in m: assert axiom_rows==[tuple(row) for row in m['axiom_rows']]
    for name,axioms in axiom_rows:
        assert {a.strip() for a in axioms.split(',')}<=allowed,(name,axioms)
    for dep,h in m.get('report_dependencies',{}).items():
        assert sha(P/(dep+'.lean'))==h['source_sha256']
        assert sha(P/(dep+'.olean'))==h['output_sha256']
        assert sha(P/(dep+'.check_v1.json'))==h['record_sha256']
    checked[module]={'source_sha256':m['source_sha256'],'output_sha256':m['output_sha256'],
        'acceptance_sha256':sha(path),'printed_axiom_footprints':len(axiom_rows)}
common=json.loads((P/'IntegratedNativeResultsV1.check_v1.json').read_text())
assert len(common['axiom_rows'])==5
assert "'N8Review.H1Caps234Join.caps234Rows_count' does not depend on any axioms" in (P/'IntegratedNativeResultsV1.check_v1.log').read_text()
s=json.loads((P/'band2529_population_domain_subtraction_v4.json').read_text())
assert s['status']=='all_parents_complete' and s['completed_parent_count']==75897
assert s['parent_status_counts']=={'closed_union_covers_sorted_parent':6761,'omitted_admissible_open_region':69136}
assert s['uncovered_sorted_open_cells_retained']==1380920
for path,h in s['input_sha256_before'].items():
    assert sha(R/path)==h==s['input_sha256_after'][path]
for pk,hk in [('retained_region_file','retained_region_sha256'),('per_parent_status_file','per_parent_status_sha256')]:
    assert sha(R/s[pk])==s[hk]
state=json.loads((A/'CURRENT_STATE.json').read_text())
assert state['latest_checkpoint']=='ACTUAL_REMAINING_WORK_v4.md'
assert state['native_mechanism_phase']['band2529_next'].startswith('Saved parent theorem is complete')
assert state['active_proof_compiler_sessions']==[] and state['active_audit_compiler_sessions']==[]
doc=A/'ACTUAL_REMAINING_WORK_v4.md'
body=doc.read_text()
for term in ['1,380,920','69,135','NOT UNDERSTOOD','234','BandCertData6','TailBelow17','G1/G2']:
    assert term in body,term
assert 'whole25–29omitted population remains unreconciled' not in body
inputs={str(path.relative_to(A)):sha(path) for path in [
    A/'ACTUAL_REMAINING_WORK_v1.md',A/'ACTUAL_REMAINING_WORK_v2.md',A/'ACTUAL_REMAINING_WORK_v3.md',doc,
    P/'ROI_INTEGRATION_REVIEW_v1.md',P/'NEXT_TWO_INDEPENDENT_REVIEW_v3.md',
    P/'next_two_acceptance_verification_v2.json',P/'band2529_sorted_domain_independent_verification_v2.json',
    P/'band2529_main_interiors_independent_v1.json']}
report={'status':'accepted scoped results integrated; no universal assembly claim',
    'previously_accepted_modules_verified':16,'common_import_check':'IntegratedNativeResultsV1',
    'new_theorems_in_integration':0,'modules':checked,'evidence_sha256':inputs,
    'paid_scopes':['exact h1 hull clearance','234 saved closed boxes to physical isolation under ordinary explicit image identification',
        'complete saved parent native cascade','first two actual tail handovers under pin/order/noBand',
        'corrected independent-bit partition and child assembly'],
    'fixed_geometry_scope':'[PROVISIONAL: covering] all75897 saved parents reconciled;6761covered/69136omitted; not proof-gap counts',
    'owed':['tail continuation and recovery-profile applicability','residual-domain matching to paid cascade mechanisms',
        'chosen universal consumer/schema joins','valid end-to-end assembly'],
    'canonical_audit_manifest_sha256':sha(A/'fresh_isolated_replay_v3.json'),
    'trust_boundary':'Local accepted source/output hashes checked; pinned external compiler/mathlib trusted as in acceptance records.',
    'source_sha256':sha(Path(__file__))}
out=P/'INTEGRATION_VERIFICATION_v1.json';assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n')
print(out)
