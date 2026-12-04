"""Verify scoped fresh-clear proof artifacts; no cascade or population execution."""
from pathlib import Path
import hashlib,json,re,gzip
from fractions import Fraction as F
P=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
names=['Root2PhysicalConsumerDec4V2', 'Root2ResidualJoinDec4V2', 'IntegratedNativeResultsV35']
verified={}
def check(name):
    if name in verified:return
    rec=P/(name+'.check_v1.json');r=json.loads(rec.read_text())
    assert r['exit_code']==0 and r['canonical_manifest_unchanged'],name
    for ext,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')]:
        assert sha(P/(name+ext))==r[key],(name,key)
    if 'axiom_rows' not in r:
        assert name=='H1HullClearanceV4', (name,'unrecognized legacy schema')
        # The original acceptance schema stores footprints only in its hashed log.
        r['axiom_rows']=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(P/(name+'.check_v1.log')).read_text())
        assert {d for d,_ in r['axiom_rows']}=={'N8Review.H1Hull.positive_endpoint_clear','N8Review.H1Hull.negative_endpoint_clear','N8Review.H1Hull.hull_clear_point'}
    assert r['axiom_rows'],name
    for decl,axes in r['axiom_rows']:
        assert {part.strip() for part in axes.split(',')}<={'propext','Classical.choice','Quot.sound'},(decl,axes)
    for dep,entry in r.get('report_dependencies',{}).items():
        for ext,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.json','record_sha256')]:
            assert sha(P/(dep+ext))==entry[key],(name,dep,key)
        check(dep)
    verified[name]={'source_sha256':r['source_sha256'],'output_sha256':r['output_sha256'],'acceptance_sha256':sha(rec),'footprints':r['axiom_rows']}
for name in names:check(name)
old=json.loads((P/'INTEGRATION_VERIFICATION_v1.json').read_text())
assert sha(P.parent/'fresh_isolated_replay_v3.json')==old['canonical_audit_manifest_sha256']

meta=json.loads((P/'Root2ResidualJoinDec4V2.json').read_text())
assert meta['lean_declarations']['closed_domain']=='N8Review.Root2NativeSeedRouteDec4V2.Root2Domain'
sources={'parents':P.parents[2]/'experiments/n8/bandwin_2529_resisters_v1.json','residual_cells':P/'band2529_population_sorted_residual_cells_v4.jsonl.gz','parent_status':P/'band2529_population_parent_status_v4.jsonl.gz','root2_proof':P/'Root2NativeSeedRouteDec4V24.lean','physical_transport':P/'Root1PhysicalTransportDec4V1.lean','physical_consumer':P/'Root2PhysicalConsumerDec4V2.lean','lean_join':P/'Root2ResidualJoinDec4V2.lean'}
for key,path in sources.items():assert sha(path)==meta['source_hashes'][key],key
parents=json.loads(sources['parents'].read_text());assert parents[2]==[2,2,4,6,7,25]
rows=[]
with gzip.open(sources['residual_cells'],'rt') as f:
    for line in f:
        row=json.loads(line)
        if row[0]==2:rows.append(row)
assert len(rows)==7 and rows==[c['source_row'] for c in meta['cells']]
status=None
with gzip.open(sources['parent_status'],'rt') as f:
    for line in f:
        row=json.loads(line)
        if row['parent_id']==2:status=row;break
assert status['tuple']==parents[2] and status['uncovered_strictly_sorted_cell_count']==7
lean=sources['lean_join'].read_text()
base=re.search(r'def Parent2OpenBox .*?: Prop :=\n(.*?)(?=\n\n)',lean,re.S).group(1)
assert 'g 0 = 1' in base
assert 'g 1 < g 2 ∧ g 2 < g 3 ∧ g 3 < g 4 ∧ g 4 < g 5 ∧ g 5 < g 6' in lean
for i,(row,cell) in enumerate(zip(rows,meta['cells'])):
    body=re.search(r'def Root2Cell'+str(i)+r' .*?: Prop :=\n(.*?)(?=\n\n)',lean,re.S).group(1)
    assert '(Parent2OpenBox g ∧ StrictParent2Order g)' in body
    lo={j:[] for j in range(1,7)};hi={j:[] for j in range(1,7)}
    for value,j in re.findall(r'([0-9]+(?:/[0-9]+)?) < g ([1-6])',base+' '+body):lo[int(j)].append(F(value))
    for j,value in re.findall(r'g ([1-6]) < ([0-9]+(?:/[0-9]+)?)',base+' '+body):hi[int(j)].append(F(value))
    for j in range(1,7):
        lower=F(parents[2][j-1])+F(row[j],16);upper=F(parents[2][j-1])+F(row[j+6],16)
        assert max(lo[j])==lower and min(hi[j])==upper,(i,j,'Lean literal bounds')
        assert F(*cell['coordinates']['g'+str(j)]['lo_open'])==lower
        assert F(*cell['coordinates']['g'+str(j)]['hi_open'])==upper
for key,path in sources.items():assert sha(path)==meta['source_hashes'][key],(key,'after')

out=P/'ROOT2_PHYSICAL_RESIDUAL_VERIFICATION_v1.json'
assert not out.exists()
review=P/'Root2PhysicalResidualReviewV2.md'
assert review.exists()
assert sum(len(verified[n]['footprints']) for n in names[:-1])==5
out.write_text(json.dumps({'status':'checked independently reviewed native actual consumer join','new_modules':names,'recursively_verified_report_modules':verified,'canonical_audit_manifest_unchanged':True,'proof_declarations':5,'saved_cell_rows':rows,'saved_input_hashes':{k:sha(v) for k,v in sources.items()},'parent_status':status,'scope':'Whole closed Root2 physical per-subject Isolation/IsolatedAt/CascadeFixes under IsArrangement, IsDmin, Root2Domain and exact normalized-image equality; physical time=s/m. All seven exact existing saved open sorted cells inherit it by domain containment. No universal physical membership or inferred closed-cell faces. Closed-parent faces covered directly by parent theorem.','review_sha256':sha(review),'script_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
