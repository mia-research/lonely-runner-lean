"""Read local Git trees and compare proof blobs to baseline current source identity."""
from pathlib import Path
import collections,hashlib,json,sqlite3,subprocess,time
OUT=Path(__file__).resolve().parent
refs=json.loads((OUT/'git_refs.json').read_text())
con=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
current=collections.defaultdict(list); drift=[];start=time.monotonic()
for path,sha in con.execute('select path,sha256 from files'):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=sha:drift.append(path);continue
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    current[blob].append(path)
totals=[];blobpaths=collections.defaultdict(list)
with (OUT/'historical_proof_sources_v1.jsonl').open('w') as stream:
    for repo in refs:
        groups=collections.defaultdict(list)
        for r in repo['refs']:groups[r['tree']].append(r['ref'])
        for tree,names in groups.items():
            raw=subprocess.check_output(['git','-C',repo['repository'],'ls-tree','-r','-z',tree])
            counts=collections.Counter()
            for entry in raw.split(b'\0'):
                if not entry:continue
                head,path=entry.split(b'\t',1);mode,kind,oid=head.decode().split();path=path.decode()
                if kind!='blob' or not path.endswith('.lean'):continue
                # Tracked Lean sources throughout each local tree; not external package objects.
                status='identical_current_source' if oid in current else 'historical_only_blob_requires_role_review'
                row={'repository':repo['repository'],'tree':tree,'refs':names,'path':path,'git_blob':oid,'status':status,'identical_current_paths':current.get(oid,[])}
                stream.write(json.dumps(row)+'\n');counts[status]+=1
                blobpaths[oid].append({'repository':repo['repository'],'tree':tree,'path':path})
            totals.append({'repository':repo['repository'],'tree':tree,'refs':names,'source_counts':dict(counts)})
summary={'status':'git_blob_identity_census_not_historical_semantic_or_replay_audit','trees':totals,'unique_historical_lean_blobs':len(blobpaths),'historical_only_lean_blobs':sum(k not in current for k in blobpaths),'current_sources_changed_since_baseline':drift,'seconds':round(time.monotonic()-start,2)}
(OUT/'historical_source_summary_v1.json').write_text(json.dumps(summary,indent=2))
(OUT/'historical_only_blobs_v1.json').write_text(json.dumps({k:v for k,v in blobpaths.items() if k not in current},indent=2))
print(json.dumps({k:v for k,v in summary.items() if k!='trees'},indent=2))
