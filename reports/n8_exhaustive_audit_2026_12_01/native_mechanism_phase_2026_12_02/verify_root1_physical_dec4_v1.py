"""Verify scoped fresh-clear proof artifacts; no cascade or population execution."""
from pathlib import Path
import hashlib,json,re,gzip
from fractions import Fraction as F
P=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
names=['Root1PhysicalTransportDec4V1', 'Root1PhysicalConsumerDec4V1', 'IntegratedNativeResultsV28']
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
out=P/'ROOT1_PHYSICAL_VERIFICATION_v1.json'
assert not out.exists()
review=P/'Root1PhysicalReviewV1.md'
assert review.exists()
assert sum(len(verified[n]['footprints']) for n in names[:-1])==6
out.write_text(json.dumps({'status':'checked independently reviewed native actual consumer join','new_modules':names,'recursively_verified_report_modules':verified,'canonical_audit_manifest_unchanged':True,'proof_declarations':6,'scope':'Physical per-subject Isolation/IsolatedAt/CascadeFixes under IsArrangement, IsDmin, Root1Domain and explicit normalized-image equality. Time=s/m, normalized closure discharged by accepted native anchor V5. No hidden universal cascade premise; membership of other physical arrangements/domains remains unproved.','review_sha256':sha(review),'script_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
