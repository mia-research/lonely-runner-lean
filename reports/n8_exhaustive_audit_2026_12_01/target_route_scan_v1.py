"""Bounded read-only target/assembly candidate scan, including saved Git blobs."""
from pathlib import Path
import collections,hashlib,importlib.util,json,re,sqlite3,subprocess
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex'); OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
spec=importlib.util.spec_from_file_location('inventory_audit',OUT/'inventory_audit.py')
inv=importlib.util.module_from_spec(spec);spec.loader.exec_module(inv)
target=re.compile(r'\b(?:LonelyRunnerEight|lonelyRunnerEight\w*|NatLonely8|ClassicalLonelyRunnerEight|ClassicalLRC8|LonelyRunner8)\b')
assembly=re.compile(r'\b(?:filterAssembly\w*|TailBelow17|BandCertData\w*|complete_tail_dispatch|classical_tail_obligations_suffice|existenceAtN_of_nat)\b')
historical=json.load(open(OUT/'historical_only_blobs_v1.json'))
artifact_matches=json.load(open(OUT/'historical_artifact_identity_reconciliation_v1.json'))['matches']
groups=collections.defaultdict(list)
for oid,locs in historical.items():groups[locs[0]['repository']].append(oid)
blobs={}
for repo,oids in groups.items():
 p=subprocess.run(['git','-C',repo,'cat-file','--batch'],input=('\n'.join(oids)+'\n').encode(),capture_output=True,check=True)
 data=p.stdout; at=0
 for expected in oids:
  end=data.index(b'\n',at); oid,kind,size=data[at:end].decode().split(); n=int(size)
  assert oid==expected and kind=='blob'
  blobs[oid]=data[end+1:end+1+n];at=end+1+n+1
 assert at==len(data)

def scan(data):
 text=data.decode(); code,errors=inv.mask_lean(text)
 return {'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'lines':text.count('\n')+1,'lexer_errors':errors,
  'target_matches':[{'line':code.count('\n',0,m.start())+1,'token':m.group()} for m in target.finditer(code)],
  'assembly_matches':[{'line':code.count('\n',0,m.start())+1,'token':m.group()} for m in assembly.finditer(code)]}

results=[]; saved=OUT/'historical_route_candidates_v1';saved.mkdir(exist_ok=True)
for oid,data in blobs.items():
 r=scan(data);r.update({'oid':oid,'locations':historical[oid],
  'current_artifact_paths':artifact_matches.get(oid,{}).get('current_artifact_paths',[]),
  'historical_only_scope':'not matching three proof-root source baselines; may exist in current docs/experiments'})
 if r['target_matches'] or r['assembly_matches']:
  p=saved/(oid+'.lean');p.write_bytes(data);r['saved_source']=str(p)
 results.append(r)
current=[]
db=sqlite3.connect(OUT/'audit.sqlite');baseline=dict(db.execute('select path,sha256 from files'))
for rel in json.load(open(OUT/'eight_target_source_candidates_v1.json'))['paths']:
 p=ROOT/rel;r=scan(p.read_bytes());r.update({'path':str(p),'matches_census':baseline.get(str(p))==r['sha256']});current.append(r)
(OUT/'target_routes_candidate_manifest_v1.json').write_text(json.dumps({'method':'comment/literal-masked lexical scan; bounded target and assembly spelling; not semantic verdict','target_pattern':target.pattern,'assembly_pattern':assembly.pattern,'current':current,'historical':results},indent=2)+'\n')
print('Historical blobs',len(results),'candidate blobs',sum(bool(x['target_matches'] or x['assembly_matches']) for x in results))
for x in results:
 if x['target_matches'] or x['assembly_matches']:
  print(x['oid'],x['locations'][0]['path'],'TARGET',sorted(set(y['token'] for y in x['target_matches'])),'ASSEMBLY',sorted(set(y['token'] for y in x['assembly_matches'])))
print('Current paths',len(current),'hash drift',[x['path'] for x in current if not x['matches_census']])
