"""Acceptance and fixed-domain provenance for both requested work fronts.
No new vectors, cascade population, certificate or canonical audit mutation.
"""
from pathlib import Path
import argparse,gzip,hashlib,json
ap=argparse.ArgumentParser();ap.add_argument('band_module');args=ap.parse_args()
P=Path(__file__).resolve().parent;A=P.parent;R=A.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules={}
for module in ['TailNewReaderInteractionV3',args.band_module]:
    record=P/(module+'.check_v1.json');m=json.loads(record.read_text())
    assert m['exit_code']==0 and m['canonical_manifest_unchanged']
    for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')]:
        assert sha(P/(module+suffix))==m[key]
    assert m['axiom_rows']
    for name,axioms in m['axiom_rows']:
        assert {a.strip() for a in axioms.split(',')} <= {'propext','Classical.choice','Quot.sound'}
    for dep,ev in m['report_dependencies'].items():
        for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.json','record_sha256')]:
            assert sha(P/(dep+suffix))==ev[key]
    modules[module]={'source_sha256':m['source_sha256'],'output_sha256':m['output_sha256'],
        'acceptance_sha256':sha(record),'printed_footprints':len(m['axiom_rows'])}
rootfile=R/'experiments/n8/bandwin_2529_resisters_v1.json'
roots=json.loads(rootfile.read_text());assert roots[48]==[2,3,3,5,7,25]
matching=[i for i,k in enumerate(roots) if k[3:]==[5,7,25] and all(1<=v and v+1<=4 for v in k[:3])]
assert matching==[0,48]
statusfile=P/'band2529_population_parent_status_v4.jsonl.gz'
with gzip.open(statusfile,'rt') as f:
    status=next(r for r in map(json.loads,f) if r['parent_id']==48)
assert status['tuple']==roots[48] and status['uncovered_strictly_sorted_cell_count']==2
residualfile=P/'band2529_population_sorted_residual_cells_v4.jsonl.gz'
records=[]
with gzip.open(residualfile,'rt') as f:
    previous=-1
    for line in f:
        row=json.loads(line);assert row[0]>=previous;previous=row[0]
        if row[0]>48:break
        if row[0]==48:records.append(row)
assert records==[[48,0,0,2,0,0,0,8,4,16,16,16,16],
                 [48,0,4,2,0,0,0,8,16,16,16,16,16]]
for row in records:
    lo=[16*k+a for k,a in zip(roots[48],row[1:7])]
    hi=[16*k+a for k,a in zip(roots[48],row[7:13])]
    assert all(16<=lo[i]<hi[i]<=64 for i in range(3))
    assert all(16*k<=lo[i]<hi[i]<=16*(k+1) for i,k in enumerate(roots[48]) if i>=3)
old=json.loads((P/'INTEGRATION_VERIFICATION_v1.json').read_text())
assert sha(A/'fresh_isolated_replay_v3.json')==old['canonical_audit_manifest_sha256']
summary=json.loads((P/'band2529_population_domain_subtraction_v4.json').read_text())
assert sha(rootfile)==summary['input_sha256_before'][str(rootfile.relative_to(R))]
assert sha(statusfile)==summary['per_parent_status_sha256']
assert sha(residualfile)==summary['retained_region_sha256']
out=P/'BOTH_FRONTS_VERIFICATION_v1.json';assert not out.exists()
out.write_text(json.dumps({'status':'accepted local applications and exact fixed-domain provenance',
    'modules':modules,'new_reader_scope':'Post-pair returned-f case resolves b,c,f and anchor; fresh-f slow-c return requires8f<3c<b. No whole-tail closure.',
    'fixed_parent_match':{'id':48,'tuple':roots[48],'residual_cells':records,
        'same_slowcore_extension_roots':matching,'whole_parent_slow_bounds':[1,4],
        'new_match_scope':'Entire parent48, using the checked continuous extension; parent0 already paid.'},
    'input_sha256':{p.name:sha(p) for p in [rootfile,statusfile,residualfile]},
    'canonical_audit_manifest_unchanged':True,'source_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
