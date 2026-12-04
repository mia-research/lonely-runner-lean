"""Independent exact source-ID/face checks for the saved geometry index.
No proof generation, speed samples, or canonical ledger mutations.
"""
from pathlib import Path
from collections import Counter
import gzip, hashlib, json
R=Path('/Users/trentpalelei/Desktop/Math Ex')
P=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
s=json.loads((P/'band2529_population_intersection_index_v1.json').read_text())
for path,h in s['input_sha256_before'].items():
    assert sha(R/path)==h==s['input_sha256_after'][path]
roots=json.loads((R/'experiments/n8/bandwin_2529_resisters_v1.json').read_text())
leaves=json.loads((R/'experiments/n8/bandwin_2529_split_leaves_v1.json').read_text())
assert all(len(row)==6 and row==sorted(row) and row[0]>=1 for row in roots)
assert all(p['D']>0 and p['K'][0]<=p['D']<=p['K'][0]+p['W'][0]
           and all(w>=0 for w in p['W']) for p in leaves)
index=R/s['positive_relation_file']
assert sha(index)==s['positive_relation_sha256']
counts=Counter();refs=set()
with gzip.open(index,'rt') as f:
    for line in f:
        row=json.loads(line)
        assert row['family']=='resister_leaf'
        pid,lid=row['parent_id'],row['source_id']
        assert (pid,lid) not in refs
        refs.add((pid,lid))
        root=roots[pid];p=leaves[lid];D=p['D']
        assert row['parent_tuple']==root
        for i,k in enumerate(root,1):
            lo=max(k*D,p['K'][i]);hi=min((k+1)*D,p['K'][i]+p['W'][i])
            assert lo<hi
            assert row['closed_clip_lo_num_den'][i-1]==[lo,D]
            assert row['closed_clip_hi_num_den'][i-1]==[hi,D]
        counts[pid]+=1
assert len(refs)==217669
for row in s['per_parent']:
    pid=row['parent_id']
    assert row['tuple']==roots[pid] and row['resister_leaf_positive']==counts[pid]
# Completeness of the positive index: independently enumerate unit cells met
# by each leaf, rather than traversing the worker's closed-intersection trie.
from itertools import product
root_ids={tuple(row):i for i,row in enumerate(roots)}
assert len(root_ids)==len(roots)
expected=set()
for lid,p in enumerate(leaves):
    D=p['D']
    ranges=[range(p['K'][i]//D,(p['K'][i]+p['W'][i]+D-1)//D) for i in range(1,7)]
    for cell in product(*ranges):
        pid=root_ids.get(cell)
        if pid is not None:expected.add((pid,lid))
assert refs==expected
modules={}
for module in ('Band2529ExactSplitV1','Band2529SplitDomainV1'):
    r=json.loads((P/(module+'.check_v1.json')).read_text())
    assert r['exit_code']==0
    assert sha(P/(module+'.lean'))==r['source_sha256']
    assert sha(P/(module+'.olean'))==r['output_sha256']
    assert sha(P/(module+'.check_v1.log'))==r['log_sha256']
    assert r['axiom_rows']
    for name,axioms in r['axiom_rows']:
        assert set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    modules[module]={'source_sha256':r['source_sha256'],'output_sha256':r['output_sha256'],
                     'theorems':len(r['axiom_rows']),'axioms':'standard three only'}
output=P/'next_two_root_verification_v1.json'
assert not output.exists()
output.write_text(json.dumps({'scope':'Exact index source/face/completeness and Lean artifact integrity; not saved-domain coverage or universal cascade applicability.',
    'positive_refs_verified':len(refs),'all_parents':len(roots),
    'positive_index_independent_enumeration_matches':True,'modules':modules},indent=2)+'\n')
print(output)
