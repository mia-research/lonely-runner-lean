"""Supplement primary partition audit with exact complete face/statement syntax checks.
No bitunion rerun, Lean, generator, or checker evaluation.
"""
from pathlib import Path
import re,json,hashlib,datetime,collections
O=Path(__file__).resolve().parent;P=O/'batch7_2941_partition_reconciliation_v1.json';J=json.loads(P.read_text());byfile=collections.defaultdict(list)
for x in J['source_piece_identity_records']:byfile[x['source']].append(x)
expected_hashes={x['path']:x['sha256'] for x in J['evidence_files']};norm=lambda s:re.sub(r'\s+','',s);rows=[];sources=[]
for fn,rr in sorted(byfile.items()):
 p=Path(fn);b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert h==expected_hashes[fn];s=b.decode();sources.append({'path':fn,'sha256':h,'matches_primary_input_hash':True})
 fs={int(i):body for i,body in re.findall(r'(?m)^noncomputable def wF0_(\d+) : Fin 7 → ℝ := ([^\n]+)',s)};gs={int(i):body for i,body in re.findall(r'(?m)^noncomputable def wF1_(\d+) : Fin 7 → ℝ := ([^\n]+)',s)};ms={int(m[1]):m for m in re.finditer(r'(?m)^theorem wpiece2941_(\d+)\b',s)}
 assert set(fs)==set(gs)==set(ms)=={r['piece_id'] for r in rr}
 for r in rr:
  i,D=r['piece_id'],r['D'];elo=f'fun i => ((wK2941_{i} i : ℝ) / {D})';ehi=f'fun i => (((wK2941_{i} i + wW2941_{i} i : ℤ) : ℝ) / {D})';assert norm(fs[i])==norm(elo) and norm(gs[i])==norm(ehi)
  a=ms[i].start();z=s.index(':=',a);statement=s[a:z];wanted=f'theorem wpiece2941_{i} (g : Fin 7 → ℝ) (hbox : ∀ i, wF0_{i} i ≤ g i ∧ g i ≤ wF1_{i} i) : Fresh.BandNoCarve.BandWindowType g';assert norm(statement)==norm(wanted)
  rows.append({'piece_id':i,'source':fn,'complete_lower_body_equal_after_whitespace_removal':True,'complete_upper_body_equal_after_whitespace_removal':True,'complete_piece_statement_equal_after_whitespace_removal':True,'lower_body_sha256':hashlib.sha256(norm(fs[i]).encode()).hexdigest(),'upper_body_sha256':hashlib.sha256(norm(gs[i]).encode()).hexdigest(),'statement_sha256':hashlib.sha256(norm(statement).encode()).hexdigest()})
assert sorted(x['piece_id'] for x in rows)==list(range(8395))
out={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'all8395fullfaceexpressionsandpiecehypothesesmatch; unchanged33primarysourcehashes; bitunionnotrepeated','primary_evidence_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'normalization':'remove whitespace only; preserve identifiers, operators, casts, denominators and complete expression/statement content','sources':sources,'pieces':rows,'count':len(rows)};(O/'batch7_2941_face_expression_check_v1.json').write_text(json.dumps(out,indent=2));print(json.dumps({k:v for k,v in out.items() if k not in ['sources','pieces']},indent=2))
