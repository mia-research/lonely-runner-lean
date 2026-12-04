"""Exact closed-domain bookkeeping of fixed4194storedroots/8395pieces.
Bit positions represent entire open microcell interiors, never arrangement point samples.
No generator, search, existing checker, or Lean is imported/executed.
"""
from pathlib import Path
from fractions import Fraction as Q
import re,json,hashlib,sqlite3,datetime,collections,math
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent;X=R/'experiments/n8';F=R/'LonelyRunnerFresh/Fresh'
C=sqlite3.connect('file:'+str(O/'audit.sqlite')+'?mode=ro',uri=True);B=dict(C.execute('select path,sha256 from files'));C.close();A={x['path']:x for x in map(json.loads,(O/'artifact_manifest.jsonl').read_text().splitlines())};E={}
def read(p):
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();base=B.get(str(p),A.get(str(p),{}).get('sha256'));E[str(p)]={'path':str(p),'bytes':len(b),'sha256':h,'baseline_sha256':base,'baseline_match':h==base,'mtime_ns':p.stat().st_mtime_ns};return b.decode()
ranges=['29_31','31_33','33_35','35_37_window','39_41'];roots={};pieces={};manifests={};allrows={};issues=[]
for ridx,rng in enumerate(ranges):
 orig='35_37' if rng=='35_37_window' else rng;rr=[]
 for l in read(X/f'frontier_box_dfs_v1_leaves64_{orig}.txt').splitlines():
  if l.strip():v=list(map(int,l.split()));rr.append((v[0],tuple(v[1:])))
 roots[rng]=rr;manifests[rng]=json.loads(read(X/f'bandwin2941_{rng}_manifest_v1.json'));pieces[rng]=collections.defaultdict(list)
 for l in read(X/f'bandwin2941_{rng}_v1.jsonl').splitlines():
  if not l.strip():continue
  q=json.loads(l);key=(rng,q['leaf'],q['piece']);assert key not in allrows;allrows[key]=q;pieces[rng][q['leaf']].append(q)
 assert len(pieces[rng])==manifests[rng]['certified_leaves'] and sum(map(len,pieces[rng].values()))==manifests[rng]['pieces']
 assert set(pieces[rng]).isdisjoint({q['leaf'] for q in manifests[rng]['failed']})
 assert set(pieces[rng])|{q['leaf'] for q in manifests[rng]['failed']}==set(range(len(rr)))
# Read actual generated declaration vectors, face denominators, payload argument values and per-piece provenance comments.
source_records=[];source_by_key={};pids=[]
for p in sorted(F.glob('BandWin2941_*_*.lean')):
 if not re.fullmatch(r'BandWin2941_\d+_\d+',p.stem):continue
 s=read(p);K={int(a):list(map(int,re.findall(r'-?\d+',b))) for a,b in re.findall(r'(?m)^def wK2941_(\d+) : Fin 7 → ℤ := !\[([^\]]+)\]',s)};W={int(a):list(map(int,re.findall(r'-?\d+',b))) for a,b in re.findall(r'(?m)^def wW2941_(\d+) : Fin 7 → ℤ := !\[([^\]]+)\]',s)};J={int(a):list(map(int,re.findall(r'-?\d+',b))) for a,b in re.findall(r'(?m)^def wJ2941_(\d+) : Fin 7 → ℤ := !\[([^\]]+)\]',s)}
 for m in re.finditer(r'/-- Piece (\d+) \(range (\d+), leaf (\d+), child (\d+)\)',s):
  pid,ridx,leaf,child=map(int,m.groups());key=(ranges[ridx],leaf,child);assert key in allrows and key not in source_by_key;q=allrows[key]
  assert K[pid]==q['k'] and W[pid]==q['w'] and J[pid]==q['j']
  ds=re.findall(r'(?m)^noncomputable def wF[01]_'+str(pid)+r' :[^\n]+/ (\d+)\)',s);assert ds==[str(q['D']),str(q['D'])],(p.name,pid,'faces')
  pm=re.search(r'bandWindow_of_int (\d+) wK2941_'+str(pid)+r' wW2941_'+str(pid)+r' wJ2941_'+str(pid)+r' (-?\d+) (-?\d+) (-?\d+) (-?\d+)',s);assert pm
  assert list(map(int,pm.groups()))==[q['D'],q['xn'],q['xd'],q['yn'],q['yd']]
  rec={'piece_id':pid,'range':key[0],'leaf':leaf,'child':child,'source':str(p),'source_line':s.count('\n',0,m.start())+1,'domain_and_payload_exact_jsonl_match':True,'D':q['D'],'k':q['k'],'w':q['w'],'jsonl_key':list(key),'payload_values':[q[x] for x in ['xn','xd','yn','yd']],'payload_gate_status':'literal source match only; no decide/gap checker evaluation'};source_records.append(rec);source_by_key[key]=rec;pids.append(pid)
 assert len(K)==len(W)==len(J)==len(re.findall(r'/-- Piece \d+ \(range ',s))
assert set(source_by_key)==set(allrows) and sorted(pids)==list(range(8395))
SCALE=512;GRID=8;N=GRID**6;FULL=(1<<N)-1
# Tensor product of coordinate index intervals, using exact integer bit shifts.
def rectangle_mask(low,high):
 if low==[0]*6 and high==[GRID]*6:return FULL
 z=((1<<(high[5]-low[5]))-1)<<low[5];stride=GRID
 for axis in range(4,-1,-1):
  y=0
  for i in range(low[axis],high[axis]):y|=z<<(i*stride)
  z=y;stride*=GRID
 assert z.bit_count()==math.prod(b-a for a,b in zip(low,high))
 return z
caps=json.loads((O/'batch6_caps_reconciliation_v1.json').read_text());capsmap={(r['D'],tuple(r['n'])):r for r in caps['ledger']};rootledger=[];pieceledger=[];rangesum={}
for rng,rr in roots.items():
 for leaf,(D,n) in enumerate(rr):
  # Every point of every parent is sorted; there is no sorted-infeasible subbox to drop here.
  gaps=[n[i+1]-(n[i]+1) for i in range(5)];sorted_all=n[0]>=D and all(x>=0 for x in gaps);assert D==64 and sorted_all
  base=[8*k for k in n];rec={'range':rng,'leaf':leaf,'D':D,'n':list(n),'parent_closed_faces':[[str(Q(k,D)),str(Q(k+1,D))] for k in n],'all_parent_points_sorted':True,'adjacent_separation_margins_in_root_integer_units':gaps,'sorted_infeasible_drop_can_contain_a_parent_point':False}
  if leaf not in pieces[rng]:
   assert (D,n) in capsmap;rec.update(status='existing_plane_domains_reconciled_batch6',piece_count=0,batch6_leaf_id=capsmap[(D,n)]['stored_leaf_id'],scope='not a member of current window-piece union by this ledger; existing two side-domain arithmetic separate from new Lean record construction');rootledger.append(rec);continue
  used=0;overlap=0;ids=[]
  for q in pieces[rng][leaf]:
   sr=source_by_key[(rng,leaf,q['piece'])];ids.append(sr['piece_id']);assert q['k'][0]==q['D'] and q['w'][0]==0
   fac=Q(SCALE,q['D']);low=[];high=[]
   for i in range(6):
    a=Q(q['k'][i+1])*fac-base[i];b=Q(q['k'][i+1]+q['w'][i+1])*fac-base[i];assert a.denominator==b.denominator==1 and 0<=a<b<=GRID
    low.append(int(a));high.append(int(b))
   mask=rectangle_mask(low,high);overlap|=used&mask;used|=mask
   pieceledger.append({'piece_id':sr['piece_id'],'range':rng,'leaf':leaf,'child':q['piece'],'relative512_grid_lower':low,'relative512_grid_upper':high,'contained_in_original_parent':True,'pin_face_exactly1':True,'exact_microcell_interiors':mask.bit_count(),'source_jsonl_domain_match':True})
  missing=FULL^used;rec.update(status='entire_closed_parent_covered_by_stored_window_pieces' if missing==0 else 'uncovered_microcell_interiors',piece_count=len(ids),piece_ids=ids,grid_scale=SCALE,grid_side=GRID,total_microcells=N,covered_microcells=used.bit_count(),missing_microcells=missing.bit_count(),interior_overlap_microcells=overlap.bit_count(),union_mask_sha256=hashlib.sha256(used.to_bytes((N+7)//8,'little')).hexdigest(),closed_boundary_argument='All piece faces integeraligned on512grid and closed. Every marked open microcell is whollyinside that piece and its closed closure is alsoinside. Full microcell union entails all points of closed parent, incl vertices/faces, since every parent point lies in some closed microcell. No point sampling/volume inference.');rootledger.append(rec)
  if missing:issues.append({'range':rng,'leaf':leaf,'first_missing_bit':(missing&-missing).bit_length()-1,'missing_microcells':missing.bit_count()})
 rangesum[rng]={'roots':len(rr),'window_roots':len(pieces[rng]),'window_pieces':sum(map(len,pieces[rng].values())),'plane_roots':sum(x['range']==rng and x['status']=='existing_plane_domains_reconciled_batch6' for x in rootledger),'closed_union_failures':sum(x['range']==rng for x in issues)}
for p in [X/'bandwin2941_compile_v1.py',X/'bandwindow_1723_gen_v1.py',F/'BandWin2941Grand.lean',F/'BandWin2941Tranche.lean',F/'BandWindow1723Data.lean']:read(p)
read_drift=[p for p,e in E.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest()!=e['sha256']]
result={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'fixed4194storedD64leaves and8395storedpieces only; no original unbounded/root enumeration completeness, no generation/search/checker/Lean run','counts':{'stored_roots':len(rootledger),'window_roots':sum(x['status']=='entire_closed_parent_covered_by_stored_window_pieces' for x in rootledger),'window_pieces':len(pieceledger),'source_piece_matches':len(source_records),'plane_roots':len(capsmap),'all_parent_points_sorted':sum(x['all_parent_points_sorted'] for x in rootledger),'uncovered_window_roots':len(issues),'roots_with_interior_overlapping_pieces':sum(x.get('interior_overlap_microcells',0)>0 for x in rootledger)},'closed_boundary_method':'integeraligned6Dclosedrectangle union via complete512grid microcell INTERIORS and closure inclusion; not6Dvolumealone or arrangementpointtraces','sorted_drop_method':'Every parent has n_i+1<=n_i+1(next coordinate) and firstlower>=pin1; hence allits points sorted and no nonempty contained child can be sorted-infeasible. Original droppedtree not required for these fixed parentdomains.','range_summary':rangesum,'issues':issues,'roots':rootledger,'pieces':pieceledger,'source_piece_identity_records':source_records,'evidence_files':list(E.values()),'baseline_drift':[p for p,e in E.items() if not e['baseline_match']],'read_run_drift':read_drift,'batch6_plane_evidence_sha256':hashlib.sha256((O/'batch6_caps_reconciliation_v1.json').read_bytes()).hexdigest()}
(O/'batch7_2941_partition_reconciliation_v1.json').write_text(json.dumps(result,indent=2));(O/'batch7_2941_piece_source_ledger_v1.json').write_text(json.dumps(source_records,indent=2));print(json.dumps({k:v for k,v in result.items() if k in ['observed_utc','counts','range_summary','issues','baseline_drift','read_run_drift']},indent=2))
