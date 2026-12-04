"""Compare current source paths/hashes to frozen audit baseline without changing it."""
from pathlib import Path
import hashlib,json,sqlite3,time,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
c=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
baseline={p:(surface,module,h) for p,surface,module,h in c.execute('select path,surface,module,sha256 from files')}
roots=[ROOT/'LonelyRunnerFresh/Fresh',ROOT/'LonelyRunner/LonelyRunner',ROOT/'LonelyRunner/LonelyRunnerFresh/Fresh']
def paths():return set(str(p) for r in roots for p in r.rglob('*.lean') if p.is_file())
initial=paths();start=time.monotonic();changed=[];added=[];volatile=[];errors=[]
for path in sorted(initial):
    p=Path(path)
    try:
        before=p.stat();raw=p.read_bytes();after=p.stat();h=hashlib.sha256(raw).hexdigest()
        row={'path':path,'sha256':h,'bytes':len(raw),'mtime_ns':after.st_mtime_ns,'changed_during_read':(before.st_size,before.st_mtime_ns)!=(after.st_size,after.st_mtime_ns)}
        if row['changed_during_read']:volatile.append(row)
        if path not in baseline:row['status']='observed_addition_pending_admission';added.append(row)
        elif h!=baseline[path][2]:row.update({'surface':baseline[path][0],'module':baseline[path][1],'baseline_sha256':baseline[path][2]});changed.append(row)
    except OSError as e:errors.append({'path':path,'error':str(e)})
ending=paths()
r={'scope':'Dated delta against frozen23249source baseline; original files table/manifest not overwritten and additions not automatically accepted/replayed.','observed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'baseline_source_files':len(baseline),'observed_source_files_at_start':len(initial),'baseline_sources_removed':sorted(set(baseline)-initial),'baseline_sources_content_changed':changed,'observed_additions':added,'changed_during_read':volatile,'read_errors':errors,'added_during_observation':sorted(ending-initial),'removed_during_observation':sorted(initial-ending),'seconds':round(time.monotonic()-start,3)}
(OUT/'batch7_source_snapshot_delta_v1.json').write_text(json.dumps(r,indent=2));print(json.dumps({k:v for k,v in r.items() if k not in ['observed_additions','baseline_sources_content_changed']},indent=2));print('added',len(added),'baseline_content_changed',len(changed))
