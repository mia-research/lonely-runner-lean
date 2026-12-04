"""Hash current n8 documents/experiments; no interpretation or execution of artifacts."""
from pathlib import Path
import hashlib,json,time,datetime
ROOT=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
paths=sorted(p for base in ['docs/n8','experiments/n8'] for p in (ROOT/base).rglob('*') if p.is_file())
start=time.monotonic(); total=0; changed=[]; counts={}; failed=[]
with (OUT/'artifact_manifest.jsonl').open('w') as stream:
 for i,p in enumerate(paths,1):
  try:
   a=p.stat(); h=hashlib.sha256()
   with p.open('rb') as f:
    while block:=f.read(1024*1024): h.update(block)
   b=p.stat(); drift=(a.st_size,a.st_mtime_ns)!=(b.st_size,b.st_mtime_ns)
   row={'path':str(p),'bytes':a.st_size,'mtime_ns':a.st_mtime_ns,'sha256':h.hexdigest(),'changed_during_read':drift}
   total+=a.st_size; counts[p.suffix]=counts.get(p.suffix,0)+1
   if drift: changed.append(str(p))
  except OSError as e:
   row={'path':str(p),'error':str(e)}; failed.append(row)
  stream.write(json.dumps(row)+'\n')
  if i%1000==0:
   stream.flush(); (OUT/'artifact_progress.json').write_text(json.dumps({'done':i,'total':len(paths),'seconds':round(time.monotonic()-start,2)}))
ending=set(str(p) for base in ['docs/n8','experiments/n8'] for p in (ROOT/base).rglob('*') if p.is_file()); initial=set(map(str,paths))
r={'status':'hash_inventory_not_content_audit','recorded_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':len(paths),'bytes':total,'suffix_counts':counts,'changed_during_read':changed,'errors':failed,'added_since_start':sorted(ending-initial),'removed_since_start':sorted(initial-ending),'seconds':round(time.monotonic()-start,2)}
(OUT/'artifact_summary.json').write_text(json.dumps(r,indent=2)); print(json.dumps(r,indent=2))
