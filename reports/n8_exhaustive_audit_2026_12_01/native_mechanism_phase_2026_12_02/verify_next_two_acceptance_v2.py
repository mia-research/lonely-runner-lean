"""Final artifact-integrity acceptance; no new proof/data computation."""
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
R=P.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules={}
allowed={'propext','Classical.choice','Quot.sound'}
for module in ('Band2529ExactSplitV1','Band2529SplitDomainV1',
               'ComparableTailFirstMovesV1','ComparableTailApplicationV1'):
    p=P/(module+'.check_v1.json');r=json.loads(p.read_text())
    assert r['exit_code']==0 and r['canonical_manifest_unchanged']
    for suffix,key in (('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')):
        assert sha(P/(module+suffix))==r[key]
    assert r['axiom_rows']
    for name,axioms in r['axiom_rows']:
        assert {v.strip() for v in axioms.split(',')}<=allowed
    modules[module]={'source_sha256':r['source_sha256'],'output_sha256':r['output_sha256'],
        'acceptance_sha256':sha(p),'theorems':len(r['axiom_rows']),
        'footprints':'standard three only'}
s=json.loads((P/'band2529_population_domain_subtraction_v4.json').read_text())
assert s['status']=='all_parents_complete' and s['completed_parent_count']==75897
for path,h in s['input_sha256_before'].items():
    assert sha(R/path)==h==s['input_sha256_after'][path]
for pathkey,hashkey in (('retained_region_file','retained_region_sha256'),
                        ('per_parent_status_file','per_parent_status_sha256')):
    assert sha(R/s[pathkey])==s[hashkey]
v=json.loads((P/'band2529_sorted_domain_independent_verification_v2.json').read_text())
assert v['parents_verified']==75897
assert v['subtraction_summary_sha256']==sha(P/'band2529_population_domain_subtraction_v4.json')
assert v['classification']=={'omitted_sorted_parent':69136,'covered_sorted_parent':6761}
p=P/'next_two_acceptance_verification_v2.json'
assert not p.exists()
p.write_text(json.dumps({'modules':modules,'total_exported_theorems':sum(r['theorems'] for r in modules.values()),
    'fixed_parent_geometry':{'parents':75897,'covered':6761,'omitted_sorted_open_domain':69136,
        'scope':'[PROVISIONAL: covering] saved-piece geometry, not mathematical isolation-gap count',
        'input_and_compressed_output_hashes_verified':True,
        'independent_parent_classification_matches':True},
    'tail_scope':'Actual first two handovers from explicit pin/order/noBand; later recovery profile and outsider conditions not discharged.',
    'partition_scope':'Corrected independent-bit partition verified; active generator and saved pieces unchanged.'},indent=2)+'\n')
print(p)
