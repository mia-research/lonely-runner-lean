"""Single-witness audit of existing artifacts and source schemas. No generation/build."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import re,json,hashlib,subprocess,datetime
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01';FR=ROOT/'LonelyRunnerFresh/Fresh'
g=list(map(F,['1','183/80','93/40','253/80','403/80','563/80','2003/80']));k=[2,2,3,5,7,25]
report={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'One stored rational witness, current source-face memberships and existing schema definitions; no population search, generation, Lean replay, or universal repair','g':list(map(str,g)),'source_files':[],'families':{}}
def key(D,K,W):return (D,tuple(K),tuple(W))
def arr(s):return list(map(int,s.split(',')))
for stem,artifact in [('BandWin2529','bandwin_2529_pieces_v2.jsonl'),('BandWin2529R','bandwin_2529_split_leaves_v1.json')]:
 pre='R' if stem.endswith('R') else ''
 pat=re.compile(r'^def wK_'+pre+r'(\d+) : Fin 7 → ℤ := !\[([^\]]+)\]\n'+r'def wW_'+pre+r'\1 : Fin 7 → ℤ := !\[([^\]]+)\]\n'+r'def wJ_'+pre+r'\1 : Fin 7 → ℤ := !\[([^\]]+)\]\n'+r'noncomputable def wF0_'+pre+r'\1 : Fin 7 → ℝ := fun i => \(\(wK_'+pre+r'\1 i : ℝ\) / \(\((\d+) : ℕ\) : ℝ\)\)',re.M)
 keys=Counter();idxs=[];hits=[];parsemiss=[]
 for p in sorted(FR.glob(stem+'_*.lean')):
  if not re.fullmatch(stem+r'_\d+',p.stem):continue
  b=p.read_bytes();s=b.decode();ms=list(pat.finditer(s));expected=len(re.findall(r'^def wK_',s,re.M))
  report['source_files'].append({'path':str(p.relative_to(ROOT)),'sha256':hashlib.sha256(b).hexdigest(),'mtime_ns':p.stat().st_mtime_ns,'parsed_pieces':len(ms)})
  if len(ms)!=expected:parsemiss.append({'path':str(p),'parsed':len(ms),'declared':expected})
  for m in ms:
   idx=int(m[1]);K,W,J=map(arr,m.group(2,3,4));D=int(m[5]);keys[key(D,K,W)]+=1;idxs.append(idx)
   if all(F(a,D)<=x<=F(a+w,D) for a,w,x in zip(K,W,g)):hits.append({'path':str(p.relative_to(ROOT)),'piece':pre+str(idx)})
 ap=ROOT/'experiments/n8'/artifact;ab=ap.read_bytes();data=json.loads(ab) if artifact.endswith('.json') else [json.loads(l) for l in ab.splitlines()]
 akeys=Counter(key(p['D'],p['K'],p['W']) for p in data)
 report['families'][stem]={'files':sum(1 for p in report['source_files'] if Path(p['path']).stem.startswith(stem+'_')),'source_pieces':len(idxs),'piece_indices_complete':sorted(idxs)==list(range(len(idxs))),'parse_misses':parsemiss,'source_geometry_matches_artifact_multiset':keys==akeys,'source_only_geometries':sum((keys-akeys).values()),'artifact_only_geometries':sum((akeys-keys).values()),'closed_source_face_membership_hits':hits,'artifact':str(ap.relative_to(ROOT)),'artifact_sha256':hashlib.sha256(ab).hexdigest()}
# BulkRowCover uses integer-unit boxes, so all non-integral coordinates force k uniquely.
assert all(F(a)<x<F(a+1) for a,x in zip(k,g[1:]))
cur=[(F(1),F(7))];steps=[]
for a in k:
 intervals=[]
 for j in range(0,7*a//8+2):
  lo=max(F(1),F(8*j+1,a));hi=min(F(7),F(8*j+7,a+1))
  if lo<=hi:intervals.append((lo,hi))
 cur=[(max(x,l),min(y,h)) for x,y in cur for l,h in intervals if max(x,l)<=min(y,h)]
 steps.append({'k':a,'root_clear_intervals':[[str(l),str(h)] for l,h in intervals],'cumulative_intersection':[[str(l),str(h)] for l,h in cur]})
report['bulk']={'forced_integer_cell':k,'method':'Complete finite lap intervals for a fixed unit root over R in [1,7], intersected with exact rationals; no search for new certificate','steps':steps,'any_root_uniform_clear_R_exists':bool(cur),'BulkRowCover_possible':bool(cur),'reason':'Every BulkRow satisfying its box at this nonintegral g must use this unique unit root; empty real R intersection rules out every scaled-integer row too.'}
# Existing schema membership on degenerate faces at the already computed landing.
R=F(2640,2003);J=[(x*R-1)//8 for x in g];gap=[(x*R-F(8*j+1),F(8*j+7)-x*R) for x,j in zip(g,J)]
assert 1<=R<=7 and all(a>=0 and b>=0 for a,b in gap)
report['existing_generic_schema_membership']={'schema_definitions':['Fresh.Certs.FixedClearCert','Fresh.Certs.WindowCert','Fresh.BandNoCarve.BandFixedR0','Fresh.BandNoCarve.BandWindowType'],'faces_lo_and_hi':list(map(str,g)),'R0_X_Y':str(R),'j':J,'exit_and_entry_margins':[[str(a),str(b)] for a,b in gap],'all_schema_face_conditions_exact':True,'status':'Point-specific arithmetic instantiation of existing structure definitions, not a new Lean theorem or a recorded tranche-piece membership; does not establish a universal cover'}
graph=json.loads((OUT/'fresh_dependency_graph.json').read_text());targets=['Fresh.BandWin2529Grand','Fresh.BandWin2529RGrand','Fresh.BandReplayBulkCompressed']
report['current_direct_importers']={t:[m for m,ds in graph.items() if t in ds] for t in targets}
# Local-ref history: inspect every distinct ref tree for path identities and possible renamed/new tranche.
refs=json.loads((OUT/'git_refs.json').read_text());hist=[]
for repo in refs:
 rp=Path(repo['repository']);trees=sorted({x['tree'] for x in repo['refs']})
 for tree in trees:
  paths=subprocess.run(['git','ls-tree','-r','--name-only',tree],cwd=rp,check=True,text=True,capture_output=True).stdout.splitlines()
  hits=[p for p in paths if re.search(r'(2529|25_29|Band2529)',p)]
  watched=[p for p in hits if re.search(r'Band2529Tranche|bandwin_2529_(split|resister|pieces)|BandWin2529(R)?Grand',p)]
  identities=[]
  for p in watched:
   if not (p.endswith('.py') or 'Grand.lean' in p or 'Tranche.lean' in p):continue
   oid=subprocess.run(['git','rev-parse',tree+':'+p],cwd=rp,check=True,text=True,capture_output=True).stdout.strip();identities.append({'path':p,'blob':oid})
  hist.append({'repository':str(rp),'tree':tree,'matching_paths':hits,'watched_source_blobs':identities})
report['historical_ref_path_inventory']=hist
# Validate unchanged after all reads.
report['source_hash_drift']=[e['path'] for e in report['source_files'] if hashlib.sha256((ROOT/e['path']).read_bytes()).hexdigest()!=e['sha256']]
(OUT/'window2529_reconciliation_v1.json').write_text(json.dumps(report,indent=2));print(json.dumps({x:report[x] for x in ['families','bulk','existing_generic_schema_membership','current_direct_importers','source_hash_drift']},indent=2))
