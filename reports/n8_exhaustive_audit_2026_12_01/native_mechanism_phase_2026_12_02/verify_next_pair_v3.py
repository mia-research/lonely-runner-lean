"""Accepted proof artifacts and independent exact root1 slice provenance.
No arrangements/cascade/certifier/population runs or canonical mutations.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse,gzip,hashlib,json,re
ap=argparse.ArgumentParser();ap.add_argument('modules',nargs='+');a=ap.parse_args()
P=Path(__file__).resolve().parent;A=P.parent;R=A.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules={}
for module in a.modules:
    rec=P/(module+'.check_v1.json');m=json.loads(rec.read_text())
    assert m['exit_code']==0 and m['canonical_manifest_unchanged']
    for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.log','log_sha256')]:
        assert sha(P/(module+suffix))==m[key]
    assert m['axiom_rows']
    for _,ax in m['axiom_rows']:
        assert {s.strip() for s in ax.split(',')}<={'propext','Classical.choice','Quot.sound'}
    for dep,e in m['report_dependencies'].items():
        for suffix,key in [('.lean','source_sha256'),('.olean','output_sha256'),('.check_v1.json','record_sha256')]:
            assert sha(P/(dep+suffix))==e[key]
    modules[module]={'source_sha256':m['source_sha256'],'output_sha256':m['output_sha256'],'acceptance_sha256':sha(rec),'footprints':m['axiom_rows']}
p=P/'root1_guarded_slice_match_v1.json';s=json.loads(p.read_text())
correction_path=P/'root1_guarded_slice_match_v3.json'
correction=json.loads(correction_path.read_text())
fix=correction['provenance_correction'];name=fix['corrected_source']
assert s['inputs_sha256'][name]==fix['previous_transcribed_value_in_v1_json']
actual=sha(P/name)
assert actual==fix['sha256_computed_from_current_file']==fix['matching_accepted_check_source_sha256']
accepted=correction['accepted_reference_source']
assert accepted['file']==name and accepted['sha256']==actual
assert sha(P/accepted['check_record'])==accepted['check_record_sha256']
assert json.loads((P/accepted['check_record']).read_text())['source_sha256']==actual
# Apply only the explicitly recorded, independently checked metadata correction.
s['inputs_sha256'][name]=actual
for name,h in s['inputs_sha256'].items():assert sha(P/name)==h
roots=json.loads((R/'experiments/n8/bandwin_2529_resisters_v1.json').read_text())
assert roots[1]==s['parent']['tuple_g1_to_g6']==[2,2,4,5,7,25]
rows=[]
with gzip.open(P/'band2529_population_sorted_residual_cells_v4.jsonl.gz','rt') as f:
    for line in f:
        row=json.loads(line)
        if row[0]>1:break
        if row[0]==1:rows.append(row)
assert len(rows)==6
record=rows[s['parent']['exact_residual_record_ordinal_zero_based']]
assert record==s['parent']['exact_residual_record']
intervals=[(F(*lo),F(*hi)) for lo,hi in s['strict_rational_open_subbox_inside_recorded_cell']['coordinate_intervals_g1_to_g6']]
for i,(lo,hi) in enumerate(intervals):
    cell_lo=roots[1][i]+F(record[i+1],16);cell_hi=roots[1][i]+F(record[i+7],16)
    assert cell_lo<lo<hi<cell_hi
assert all(intervals[i][1]<intervals[i+1][0] for i in range(5))
assert 1<intervals[0][0]
marginA=7*intervals[3][0]-9*intervals[2][1]
marginG=7*intervals[5][0]-41*intervals[2][1]
assert marginA==F(1,5)>0 and marginG==F(187,20)>0
band_modules=[m for m in a.modules if m.startswith('Root1EndpointSlowTransfer')]
assert band_modules
src=(P/(band_modules[-1]+'.lean')).read_text().split('def Root1ResidualSlice',1)[1].split('theorem ',1)[0]
assert 'g 0 = 1' in src
los={int(i):F(int(n),int(d)) for n,d,i in re.findall(r'(\d+)/(\d+) < g (\d)',src)}
his={int(i):F(int(n),int(d)) for i,n,d in re.findall(r'g (\d) < (\d+)/(\d+)',src)}
assert [(los[i],his[i]) for i in range(1,7)]==intervals
old=json.loads((P/'INTEGRATION_VERIFICATION_v1.json').read_text())
assert sha(A/'fresh_isolated_replay_v3.json')==old['canonical_audit_manifest_sha256']
out=P/'NEXT_PAIR_VERIFICATION_v1.json';assert not out.exists()
out.write_text(json.dumps({'status':'accepted scoped applications; root1 match independently verified',
'modules':modules,'root1_match':{'parent_id':1,'within_parent_residual_ordinal':2,'residual_record':record,
'scope':'[PROVISIONAL: covering] strict nonempty open subbox of one omitted cell; not whole parent/cell',
'guard_margins_num_den':[[marginA.numerator,marginA.denominator],[marginG.numerator,marginG.denominator]],
'compiled_slice_definition_matches_json':True,'input_match_report_sha256':sha(p)},
'provenance_correction_sha256':sha(correction_path),'explicit_metadata_correction_checked':fix,
'canonical_audit_manifest_unchanged':True,'source_sha256':sha(Path(__file__))},indent=2)+'\n')
print(out)
