"""Current-source port comparison: only remove one PORTED header and rename import modules."""
from pathlib import Path
import re,json,hashlib,sqlite3,collections,difflib,datetime
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent
J=json.loads((O/'batch3_checker_core_inventory_v1.json').read_text());ps=[Path(x['path']) for x in J['files'] if x['module'].startswith('Fresh.Nv_')];assert len(ps)==96
C=sqlite3.connect('file:'+str(O/'audit.sqlite')+'?mode=ro',uri=True);B=dict(C.execute('select path,sha256 from files'));C.close()
H=re.compile(r'\A-- PORTED [^\n]* from ([^\n]+\.lean)\n');M={};meta={}
for p in ps:
 s=p.read_text();h=H.match(s);assert h,p
 rel=h[1];old='LonelyRunner.'+rel.removeprefix('LonelyRunner/LonelyRunner/').removesuffix('.lean').replace('/','.');new='Fresh.'+p.stem;M[old]=new;meta[p]=(s,h,rel,old,new)
def normalize(s,strip_header=False):
 if strip_header:s=H.sub('',s,count=1)
 return re.sub(r'(?m)^(import[ \t]+)(\S+)',lambda m:m[1]+M.get(m[2],m[2]),s)
rows=[];diffs=[]
for p,(s,h,rel,old,new) in meta.items():
 q=R/rel;r={'module':new,'path':str(p),'sha256':hashlib.sha256(s.encode()).hexdigest(),'baseline_sha256':B.get(str(p)),'declared_original_path':str(q),'original_module':old,'normalization':'remove exactly initial PORTED comment line; replace only import module token via complete 96-header mapping; preserve all other bytes/order/whitespace/comments'}
 if not q.exists():r['status']='missing_declared_original_source'
 else:
  b=q.read_bytes();t=b.decode();a=normalize(s,True);c=normalize(t);r.update(original_sha256=hashlib.sha256(b).hexdigest(),original_baseline_sha256=B.get(str(q)),original_matches_baseline=B.get(str(q))==hashlib.sha256(b).hexdigest(),normalized_port_sha256=hashlib.sha256(a.encode()).hexdigest(),normalized_original_sha256=hashlib.sha256(c.encode()).hexdigest(),normalized_equal=a==c,exact_after_header_only=H.sub('',s,count=1)==t)
  r['status']='exact_current_source_after_header_and_import_rename' if a==c else 'current_original_body_difference'
  if a!=c:
   d=list(difflib.unified_diff(c.splitlines(),a.splitlines(),fromfile=str(q),tofile=str(p),n=3));r['diff_lines']=len(d);r['diff_excerpt']=d[:100];diffs+=d
 rows.append(r)
out={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'96 current Nv sources in688closure; historical port-commit identity not inferred','normalization_map':M,'status_counts':dict(collections.Counter(r['status'] for r in rows)),'files':rows};(O/'batch3_nv_port_provenance_v1.json').write_text(json.dumps(out,indent=2));(O/'batch3_nv_port_provenance_diff_v1.txt').write_text('\n'.join(diffs)+'\n');print(json.dumps({'counts':out['status_counts'],'differences':[{k:r[k] for k in ['module','status','diff_lines'] if k in r} for r in rows if not r.get('normalized_equal')],'original_baseline_drift':[r['module'] for r in rows if r.get('original_matches_baseline')==False]},indent=2))
