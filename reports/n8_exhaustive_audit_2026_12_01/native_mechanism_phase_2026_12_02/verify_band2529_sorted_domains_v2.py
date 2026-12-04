"""Independent Boolean domain check using active-box masks and memoized axes.
[PROVISIONAL: covering] Verifies saved geometric domains only, not isolation.
Run after the fixed-root aligned-cell report is complete. No speed witnesses.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import gzip,hashlib,json
P=Path(__file__).resolve().parent
R=P.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
s=json.loads((P/'band2529_population_domain_subtraction_v4.json').read_text())
assert s['status']=='all_parents_complete'
for path,h in s['input_sha256_before'].items():
    assert sha(R/path)==h==s['input_sha256_after'][path]
roots=json.loads((R/'experiments/n8/bandwin_2529_resisters_v1.json').read_text())
boxes=[[] for _ in roots]
with gzip.open(P/'band2529_population_positive_intersections_v1.jsonl.gz','rt') as f:
    for line in f:
        row=json.loads(line)
        boxes[row['parent_id']].append((
            tuple(n*(16//d) for n,d in row['closed_clip_lo_num_den']),
            tuple(n*(16//d) for n,d in row['closed_clip_hi_num_den'])))
assert sha(R/s['per_parent_status_file'])==s['per_parent_status_sha256']
with gzip.open(R/s['per_parent_status_file'],'rt') as f:
    parent_rows=[json.loads(line) for line in f]
assert len(parent_rows)==len(roots)==s['completed_parent_count']
counts=Counter()
for pid,(k,bs,row) in enumerate(zip(roots,boxes,parent_rows)):
    assert pid==row['parent_id'] and k==row['tuple']
    axes=[]
    for i in range(6):
        cuts=sorted({16*k[i],16*(k[i]+1)}|{v[i] for b in bs for v in b})
        axis=[]
        for a,b in zip(cuts,cuts[1:]):
            mask=sum(1<<j for j,(lo,hi) in enumerate(bs) if lo[i]<=a and b<=hi[i])
            axis.append((a,b,mask))
        axes.append(axis)
    @lru_cache(None)
    def has_hole(i,active,prefix):
        if i==6:return active==0
        for a,b,mask in axes[i]:
            nextprefix=max(prefix,a)
            if nextprefix<b and has_hole(i+1,active&mask,nextprefix):return True
        return False
    hole=has_hole(0,(1<<len(bs))-1,16)
    assert hole==(row['uncovered_strictly_sorted_cell_count']>0),pid
    counts['omitted_sorted_parent' if hole else 'covered_sorted_parent']+=1
out=P/'band2529_sorted_domain_independent_verification_v2.json'
assert not out.exists()
out.write_text(json.dumps({'scope':'[PROVISIONAL: covering] Independent active-box-mask decision for each fixed sorted parent; no cascade or isolation claim.',
    'parents_verified':len(roots),'classification':dict(counts),
    'subtraction_summary_sha256':sha(P/'band2529_population_domain_subtraction_v4.json'),
    'source_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
print(dict(counts))
