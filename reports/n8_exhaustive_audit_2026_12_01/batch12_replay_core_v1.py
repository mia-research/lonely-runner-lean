"""Bounded, checkpointed source replay toward existing checker core; no active outputs."""
from pathlib import Path
import json,subprocess,time,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
manifest=OUT/'fresh_isolated_replay_v3.json'
initial=json.loads(manifest.read_text())
(OUT/'batch12_initial_replay_snapshot_v1.json').write_text(json.dumps(initial,indent=2))
initial_checked={m for m,v in initial['modules'].items() if v['status']=='checked'}
start=time.monotonic(); stages=[]; reason='module_limit'; added=set()
def save():
    r={'target':'Fresh.TailWidthCert','source_import_closure':688,'maximum_new_modules':80,'between_module_wall_budget_seconds':900,'per_module_timeout_seconds':300,'status':'running','stop_reason':None,'new_checked_modules':sorted(added),'stages':stages,'seconds':round(time.monotonic()-start,3),'external_boundary':'Pinned external compiler/package artifacts trusted; every local output rebuilt or hash-validated in isolated build.'}
    tmp=OUT/'batch9_replay_progress_v1.tmp';tmp.write_text(json.dumps(r,indent=2));tmp.replace(OUT/'batch12_replay_progress_v1.json')
    return r
save()
for k in range(80):
    if time.monotonic()-start>=900:reason='between_module_wall_budget';break
    cmd=['python3',str(OUT/'replay_isolated_v3.py'),'Fresh.TailWidthCert','--limit','1','--timeout','300']
    t=time.monotonic();result=subprocess.run(cmd,cwd=ROOT,text=True,capture_output=True)
    state=json.loads(manifest.read_text())
    now={m for m,v in state['modules'].items() if v['status']=='checked'}
    new=now-initial_checked-added;added|=new
    status={m:v for m,v in state['modules'].items() if v['status']!='checked'}
    stage={'stage':k+1,'command':cmd,'raw_exit_code':result.returncode,'new_checked':sorted(new),'seconds':round(time.monotonic()-t,3),'stdout':result.stdout,'stderr':result.stderr,'closure_checked':state.get('closure_checked'),'closure_size':state.get('closure_size'),'nonchecked_records':status}
    stages.append(stage);save()
    print(json.dumps({'stage':k+1,'new_checked':sorted(new),'closure_checked':state.get('closure_checked'),'seconds':stage['seconds'],'nonchecked':{m:v['status'] for m,v in status.items()}}),flush=True)
    if status:reason='first_nonchecked_record';break
    if result.returncode==0:
        assert state['closure_checked']==state['closure_size'];reason='target_complete';break
    if result.returncode!=2 or not new:reason='unexpected_driver_result';break
final=save();final.update({'status':'stopped_at_recorded_boundary','stop_reason':reason,'finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()})
(OUT/'batch12_replay_progress_v1.json').write_text(json.dumps(final,indent=2))
print(json.dumps({'stop_reason':reason,'added':len(added),'seconds':final['seconds']},indent=2),flush=True)
