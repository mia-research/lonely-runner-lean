"""Verify scoped fresh-clear proof artifacts; no cascade or population execution."""
from pathlib import Path
import hashlib,json,re,gzip
from fractions import Fraction as F
P=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
names=['Root1Slow12RollingDec3V1','TailFreshOutsiderRollingDec3V4','TailFreshOutsiderRollingDec3EntryV4','IntegratedNativeResultsV11']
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
out=P/'ROLLING_UFACE_HANDOVER_VERIFICATION_v1.json'
assert not out.exists()
R=P.parent.parent.parent
record=P/'Root1ResidualJoinDec3V2.json'
d=json.loads(record.read_text())
for name,h in d['source_hashes'].items():
    f=(R/name) if '/' in name else (P/name)
    assert sha(f)==h,(name,'source changed')
assert sha(P/'Root1ResidualJoinDec3V2.py')==d['script_sha256']
roots=json.loads((R/'experiments/n8/bandwin_2529_resisters_v1.json').read_text())
assert roots[1]==[2,2,4,5,7,25]
rows=[]
with gzip.open(P/'band2529_population_sorted_residual_cells_v4.jsonl.gz','rt') as fh:
    for line in fh:
        r=json.loads(line)
        if r[0]>1:break
        if r[0]==1:rows.append(r)
assert len(rows)==len(d['cells'])==6
src=(P/'Root1ResidualJoinDec3V3.lean').read_text()
def body(name):
    return src.split('def '+name+' ',1)[1].split(':=',1)[1].split('/--',1)[0].split('\ndef ',1)[0]
def bounds(text, base=None):
    b=[list(x) for x in base] if base else [[F(-1000),F(1000)] for _ in range(6)]
    for val,i in re.findall(r'(\d+(?:/\d+)?)\s*<\s*g\s+([1-6])',text):
        b[int(i)-1][0]=max(b[int(i)-1][0],F(val))
    for i,val in re.findall(r'g\s+([1-6])\s*<\s*(\d+(?:/\d+)?)',text):
        b[int(i)-1][1]=min(b[int(i)-1][1],F(val))
    return b
base=bounds(body('Parent1OpenBox'))
for i,(r,c) in enumerate(zip(rows,d['cells'])):
    assert c['source_record']==r and c['residual_ordinal_zero_based']==i
    expected=[[F(roots[1][k])+F(r[1+k],16),F(roots[1][k])+F(r[7+k],16)] for k in range(6)]
    assert bounds(body('Root1Cell'+str(i)),base)==expected,(i,'Lean cell narrowing or expansion')
    assert [[F(*lo),F(*hi)] for lo,hi in c['absolute_open_intervals_g1_to_g6']]==expected
assert [i for i,c in enumerate(d['cells']) if c['BoxXY_open_subbox_contained']]==[3]
assert [i for i,c in enumerate(d['cells']) if c['Root1ResidualSlice_open_box_contained']]==[2]
geometry={'scope':'[PROVISIONAL: covering] exact six open sorted source-cell bounds and subbox joins only; not whole-cell clearance','six_source_rows':rows,'lean_numeric_cell_bounds_match_source':True,'source_record_sha256':sha(record)}
mutation=P/'TailOutsiderDec3SourceMutationV1.json'
assert json.loads(mutation.read_text())['accepted_original_source_sha256']==json.loads((P/'TailOutsiderDec3V3.check_v1.json').read_text())['source_sha256']

out.write_text(json.dumps({'status':'accepted native Root1 U-face application and returning-b late-phase/next-selector branch; no universal closure','new_modules':names,'recursively_verified_report_modules':verified,'canonical_audit_manifest_unchanged':True,'scope':'Root1Domain with65g2≤7g6 has actualCascadeFixes; Cell2/3/5 corollaries retainthisface. ActualG→H(b)→J(x) andbactiveJ forces3x<b, lateclearxGphase, andnextactualq (mayb), notlaterwhole-tailclosure.','exact_cell_validation':geometry,'historical_source_mutation_record_sha256':sha(mutation),'reviews_sha256':{n:sha(P/n) for n in ['Root1Slow12RollingReviewV1.md','TailFreshOutsiderRollingReviewV1.md']},'script_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
