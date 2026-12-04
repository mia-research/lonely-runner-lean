"""Read-only reference compiled declarations, explicitly NOT current-source clean replay."""
from pathlib import Path
import hashlib,json,os,sqlite3,subprocess,time,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
progress=json.loads((OUT/'batch3_replay_progress_v1.json').read_text())
assert progress['status']!='running', 'Wait for sole audit compiler to stop'
g=json.loads((OUT/'fresh_dependency_graph.json').read_text());closure=set();todo=['Fresh.TailWidthCert']
while todo:
    n=todo.pop()
    if n in closure:continue
    closure.add(n);todo.extend(g[n])
c=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
files={m:{'source':s,'source_baseline_sha256':h,'binary':b} for m,s,h,b in c.execute("select module,path,sha256,olean_path from files where surface='fresh'") if m in closure}
def snapshot():
    return {m:dict(v,source_current_sha256=hashlib.sha256(Path(v['source']).read_bytes()).hexdigest(),binary_sha256=hashlib.sha256(Path(v['binary']).read_bytes()).hexdigest()) for m,v in files.items()}
before=snapshot()
state=json.loads((OUT/'fresh_isolated_replay_v3.json').read_text())
reference_build=ROOT/'LonelyRunnerFresh/build'
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(reference_build)]+state['external_paths'])
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean'
assert hashlib.sha256(lean.read_bytes()).hexdigest()==state['context']['compiler_sha256']
cmd=[str(lean),'batch3_reference_core_export_v2.lean'];log=OUT/'batch3_reference_core_export_v2.log';start=time.monotonic()
try:
    with log.open('w') as stream:
        r=subprocess.run(cmd,cwd=OUT,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
    status='inspected_reference' if r.returncode==0 else 'reference_probe_failed';rc=r.returncode
except subprocess.TimeoutExpired:status='reference_probe_timeout';rc=None
after=snapshot();drift=[m for m in files if before[m]!=after[m]]
decls=[];targets=[];imports=[];parse_errors=[]
for line in log.read_text().splitlines():
    for prefix,bag in [('AUDIT_DECL ',decls),('AUDIT_TARGET ',targets),('AUDIT_IMPORT ',imports)]:
        if line.startswith(prefix):
            try:bag.append(json.loads(line[len(prefix):]))
            except json.JSONDecodeError:parse_errors.append(line[:500])
with (OUT/'batch3_reference_direct_dependencies_v2.jsonl').open('w') as stream:
    for d in decls:stream.write(json.dumps(d)+'\n')
(OUT/'batch3_reference_selected_types_v2.json').write_text(json.dumps(targets,indent=2))
summary={'status':status,'recorded_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':rc,'seconds':round(time.monotonic()-start,3),'command':cmd,'LEAN_PATH':env['LEAN_PATH'],'compiler_sha256':state['context']['compiler_sha256'],'reference_inputs_before':before,'reference_inputs_after':after,'input_drift':drift,'source_baseline_drift':[m for m,v in before.items() if v['source_current_sha256']!=v['source_baseline_sha256']],'actual_fresh_imports':sorted(a['module'] for a in imports),'unhashed_actual_fresh_imports':sorted(set(a['module'] for a in imports)-set(files)),'expected_fresh_not_imported':sorted(set(files)-set(a['module'] for a in imports)),'local_reference_declarations':len(decls),'selected_reference_signatures':len(targets),'parse_errors':parse_errors,'boundary':'REFERENCE EXISTING BINARIES ONLY. Source hashes recorded for comparison; no claim those binaries correspond to current source. External pinned compiler/package artifacts trusted. Not added to clean replay counts.'}
(OUT/'batch3_reference_core_probe_v2.json').write_text(json.dumps(summary,indent=2))
print(json.dumps({k:v for k,v in summary.items() if not k.startswith('reference_inputs')},indent=2))
assert status=='inspected_reference' and not drift and not parse_errors and len(targets)==12

assert not summary['unhashed_actual_fresh_imports'] and not summary['expected_fresh_not_imported'], 'Reference import context differs from hashed source closure'
