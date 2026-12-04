#!/usr/bin/env python3
"""Replay one existing A-row exception with exact Fraction arithmetic.
[PROVISIONAL: counting tool] The finite loop is bounded only by this row's
already-recorded clear witness R*=9/7; it asserts every actual max step.
No population, cascade file, or verifier is rerun.
"""
import csv, gzip, hashlib, json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
PATTERN = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/zcode_tail_worker_v1/PATTERN_rows_A_v4.tsv.gz'
TUPLES = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/comparable_family_study_2026_12_04/run_v1/A_tuples_v1.tsv.gz'
TRACES = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/comparable_family_study_2026_12_04/run_v1/A_cascades_v1.jsonl'
EXPECTED = {
 'pattern_sha256':'107a6d59c22148439f48aef8c391fe1dc250d65da86c446854e02e6a925b95e8',
 'tuples_sha256':'02eacec459d54c7d4ec1f061149d3a75c3d99182ae7170220d8022f07440a4b5',
 'traces_sha256':'1a833eebf3c157675d1b2585a1645f1dff9083a9698426346fa7063436267b5c',
}
OUT = Path(__file__).with_name('trace_first_rd_untraced_k2.json')

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read_tsv_gz(p):
    with gzip.open(p, 'rt', newline='') as f: return list(csv.DictReader(f, delimiter='\t'))
def ceilq(x): return -((-x.numerator)//x.denominator)
def dist(d,r):
    z=d*r/8; frac=z-(z.numerator//z.denominator)
    return min(frac,1-frac)
def in_way(d,r): return dist(d,r)<F(1,8)
def opening(d,r): return F(8*ceilq((d*r-1)/8)+1,d)
def fmt(x): return str(x)

hashes={'pattern_sha256':sha(PATTERN),'tuples_sha256':sha(TUPLES),'traces_sha256':sha(TRACES)}
assert hashes==EXPECTED, (hashes,EXPECTED)
# The v4 definition of the parked Rd subset is K2plus, R* before the first
# qualifying long S6 component (Rd_first=0), with a later qualifying hit.
eligible=[r for r in read_tsv_gz(PATTERN) if r['dataset']=='A' and r['start_class']=='K2plus' and r['Rd_first']=='0' and r['Rd_hit']=='1']
pat=min(eligible, key=lambda r:int(r['index']))
idx=int(pat['index'])
primary=next(r for r in read_tsv_gz(TUPLES) if int(r['index'])==idx)
assert [int(primary[f'h{i}']) for i in range(7)]==[int(pat[f'h{i}']) for i in range(7)]
assert primary['smallest_R']==pat['R_star']=='9/7'
assert primary['empty']=='0'
g=[F(int(primary[f'h{i}']),int(primary['denominator'])) for i in range(7)]
witness=F(primary['smallest_R'])
assert all(dist(d,witness)>=F(1,8) for d in g)
# Ensure this selected exception is absent from the already-saved cascade sample.
with open(TRACES) as f:
    trace_indices={int(json.loads(line)['index']) for line in f}
assert idx not in trace_indices
# Recompute just this trajectory, retaining all tied active readers and setters.
r=F(1); events=[]
while True:
    active=[i for i,d in enumerate(g) if in_way(d,r)]
    e={'R':fmt(r),'active_indices':active,'active_readings':[fmt(g[i]) for i in active],
       'distances':[fmt(dist(d,r)) for d in g]}
    if not active:
        assert r==witness, (r,witness)
        e.update(target=fmt(r),setters=[],isMove=True)
        events.append(e); break
    opens={i:opening(g[i],r) for i in active}
    target=max(opens.values()); setters=[i for i in active if opens[i]==target]
    assert target>r and target<=witness
    # Independent target condition: each active reader's opening is <= target;
    # at least one realizes target, and all co-maximal setters are retained.
    assert all(opens[i]<=target for i in active) and any(opens[i]==target for i in active)
    e.update(target=fmt(target),opening_by_index={str(i):fmt(v) for i,v in opens.items()},
             setters=setters,setter_readings=sorted({fmt(g[i]) for i in setters}),isMove=True)
    events.append(e); r=target
result={
 'record_id':idx,'selection':'first A pattern row with start_class=K2plus, Rd_first=0, Rd_hit=1',
 'hashes':hashes,'primary_tuple':[fmt(x) for x in g],
 'primary_tuple_metadata':{'denominator':primary['denominator'],'empty':primary['empty'],
   'clear_length':primary['clear_length'],'smallest_R':primary['smallest_R'],'components':int(primary['components'])},
 'pattern_metadata':{k:pat[k] for k in ('start_class','Rd_first','Rd_hit','R_star','S6_at_R_star_lo','S6_at_R_star_hi','its_length','slack_g6_at_R_star','two_over_g6')},
 'saved_cascade_record_present':False,'saved_witness_directly_rechecked':True,
 'image_cardinality':len(set(g)),'physical_realization_supplied':False,
 'replay':{'steps':len(events)-1,'fix':fmt(r),'status':'fixed at saved witness','events':events},
 'scope':'One finite saved row; no noBand inference and no generality claim.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'record_id':idx,'tuple':[fmt(x) for x in g],'steps':len(events)-1,'fix':fmt(r),'out':str(OUT),'hashes':hashes},indent=2))
