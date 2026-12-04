"""Checkpointed per-surface replay; never falls back to campaign build outputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import time

OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('targets',nargs='+')
ap.add_argument('--surface',choices=['fresh','original','nested_fresh'],default='fresh')
ap.add_argument('--limit',type=int,default=10)
ap.add_argument('--timeout',type=int,default=120)
args=ap.parse_args()
con=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
con.row_factory=sqlite3.Row
surface=args.surface
prefix='LonelyRunner' if surface=='original' else 'Fresh'
source_root=ROOT / {'fresh':'LonelyRunnerFresh','original':'LonelyRunner','nested_fresh':'LonelyRunner/LonelyRunnerFresh'}[surface]
files={r['module']:dict(r) for r in con.execute('select * from files where surface=?',(surface,))}
deps={m:[] for m in files}
for m,imp in con.execute('select f.module,i.imported from files f join imports i on f.id=i.file_id where f.surface=?',(surface,)):
    if imp.startswith(prefix+'.'): deps[m].append(imp)
closure=set(); todo=list(args.targets)
while todo:
    m=todo.pop()
    if m in closure: continue
    if m not in files: raise SystemExit(f'Missing local source: {m}')
    closure.add(m); todo.extend(deps[m])
order=json.loads((OUT/f'{surface}_topological_order.json').read_text())
if not closure.issubset(order): raise SystemExit('Unresolved dependency cycle or incomplete ordering')
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean'
lp=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT/'LonelyRunner',text=True).strip().split(':')
excluded=str(ROOT/'LonelyRunner/.lake/build/lib/lean')
external=[p for p in lp if p!=excluded]
build=OUT/f'{surface}_isolated_build_v2'; build.mkdir(exist_ok=True)
logs=OUT/f'{surface}_isolated_logs_v2'; logs.mkdir(exist_ok=True)
env=os.environ.copy(); env['LEAN_PATH']=':'.join([str(build)]+external)
manifest=OUT/f'{surface}_isolated_replay_v2.json'
state=json.loads(manifest.read_text()) if manifest.exists() else {'trust_boundary':'Rebuilt local dependencies for this surface only; external package/toolchain oleans trusted. No existing campaign build fallback.','modules':{}}
state['lean_version']=subprocess.check_output([str(lean),'--version'],text=True).strip()
state['external_paths']=external
state['requested_targets']=args.targets
state['surface']=surface
done=0
for m in order:
    if m not in closure: continue
    f=files[m]; src=Path(f['path']); op=build/(m.replace('.','/')+'.olean')
    digest=hashlib.sha256(src.read_bytes()).hexdigest()
    prior=state['modules'].get(m,{})
    dh={d:state['modules'].get(d,{}).get('output_sha256') for d in deps[m]}
    if digest!=f['sha256']:
        state['modules'][m]={'status':'source_drift','baseline_sha256':f['sha256'],'current_sha256':digest}; break
    if any(state['modules'].get(d,{}).get('status')!='checked' for d in deps[m]):
        state['modules'][m]={'status':'dependency_not_checked','dependencies':deps[m]}; break
    if prior.get('status')=='checked' and prior.get('source_sha256')==digest and prior.get('dependency_output_hashes')==dh and op.exists() and hashlib.sha256(op.read_bytes()).hexdigest()==prior.get('output_sha256'): continue
    if done>=args.limit: break
    op.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(m+'.log'); cmd=[str(lean),str(src.relative_to(source_root)),'-R','.', '-o',str(op)]
    t=time.monotonic(); row={'status':'running','source_sha256':digest,'dependency_output_hashes':dh,'command':cmd}
    state['modules'][m]=row; manifest.write_text(json.dumps(state,indent=2))
    try:
        with log.open('w') as stream:
            result=subprocess.run(cmd,cwd=source_root,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=args.timeout)
        row['exit_code']=result.returncode
        row['status']='checked' if result.returncode==0 and op.exists() else 'failed'
    except subprocess.TimeoutExpired:
        row['status']='timeout'
    row['seconds']=round(time.monotonic()-t,3); row['log']=str(log)
    if hashlib.sha256(src.read_bytes()).hexdigest()!=digest: row['status']='source_drift'
    if row['status']=='checked': row['output_sha256']=hashlib.sha256(op.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(state,indent=2)); print(m,row['status'],row['seconds'],flush=True)
    done+=1
    if row['status']!='checked': break
state['closure_size']=len(closure)
state['closure_checked']=sum(state['modules'].get(m,{}).get('status')=='checked' for m in closure)
manifest.write_text(json.dumps(state,indent=2))

if state['closure_checked'] != state['closure_size']:
    raise SystemExit(2)
