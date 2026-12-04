"""Verify the accepted tail applications and their local dependency evidence.
No arrangements, certificates, or canonical audit records are generated.
"""
from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
A=P.parent
R=A.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
checked={}
for module,nrows in [('TailThirdHandoverV2',6),('TailPairReturnResolutionV4',2),('IntegratedNativeResultsV2',3)]:
    record=P/(module+'.check_v1.json');m=json.loads(record.read_text())
    assert m['exit_code']==0 and m['canonical_manifest_unchanged']
    for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')]:
        assert sha(P/(module+suffix))==m[key]
    assert len(m['axiom_rows'])==nrows
    for name,axioms in m['axiom_rows']:
        assert {a.strip() for a in axioms.split(',')}=={'propext','Classical.choice','Quot.sound'}
    for dep,ev in m['report_dependencies'].items():
        for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.json','record_sha256')]:
            assert sha(P/(dep+suffix))==ev[key]
    checked[module]={'source_sha256':m['source_sha256'],'output_sha256':m['output_sha256'],
        'acceptance_sha256':sha(record),'printed_footprints':nrows,'axioms':'standard three only'}
old=json.loads((P/'INTEGRATION_VERIFICATION_v1.json').read_text())
assert old['canonical_audit_manifest_sha256']==sha(A/'fresh_isolated_replay_v3.json')
report=P/'tail_two_move_outsider_face_v1.md'
source_hashes={}
for source,h in re.findall(r'\| `([^`]+)` \| `([a-f0-9]{64})` \|',report.read_text()):
    path=R/'LonelyRunnerFresh'/source if source.startswith('Fresh/') else P/source
    assert sha(path)==h,source
    source_hashes[source]=h
assert len(source_hashes)==9
out=P/'TAIL_CONTINUATION_VERIFICATION_v1.json';assert not out.exists()
out.write_text(json.dumps({'status':'accepted native tail application; not whole-tail isolation',
    'modules':checked,'new_public_application_theorems':3,'new_helper_and_application_footprints':8,
    'no_physical_lift_needed_for_new_finite_set_theorems':True,
    'premises':'g0=1,Monotone g,negation of exact saved clear-point shape; no core-clear or near-kernel premise',
    'mechanism':'Actual third setter is outside{b,c}, or actual b-return clears{b,c,1} and forces outside{b,c,1} at the next actual maximum.',
    'late_fresh_signature':'First-setter repeat requires3c<b and integerK withK+19/24<cT≤K+7/8; initiallycapturedc forces3b<c andbclearatC.',
    'unresolved':'NOT UNDERSTOOD: forcing/profile applicability of the genuinely new reader together with remaining outsiders; no final isolation implied.',
    'source_face_report_sha256':sha(report),'source_face_report_inputs':source_hashes,
    'canonical_audit_manifest_unchanged_since_integration':True,
    'failed_drafts_excluded':['TailThirdHandoverV1','TailPairReturnResolutionV1','TailPairReturnResolutionV2','TailPairReturnResolutionV3'],
    'trust_boundary':'Accepted local source/output/import hashes checked; pinned external compiler/mathlib trusted per check records.',
    'source_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
