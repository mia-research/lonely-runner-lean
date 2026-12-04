"""Reference artifact evidence for a conditional tranche theorem, not clean replay/history attestation."""
from pathlib import Path
import hashlib,json,os,re,sqlite3,subprocess,time,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
assert json.loads((OUT/'batch5_replay_progress_v1.json').read_text())['status']!='running'
g=json.loads((OUT/'fresh_dependency_graph.json').read_text());closure=set();todo=['Fresh.BandWin2941Grand']
while todo:
    m=todo.pop()
    if m in closure:continue
    closure.add(m);todo.extend(g[m])
c=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
paths={m:(s,h,b) for m,s,h,b in c.execute("select module,path,sha256,olean_path from files where surface='fresh'") if m in closure}
def snapshot():
    return {m:{'source':s,'baseline_sha256':h,'source_sha256':hashlib.sha256(Path(s).read_bytes()).hexdigest(),'reference_binary':b,'binary_sha256':hashlib.sha256(Path(b).read_bytes()).hexdigest()} for m,(s,h,b) in paths.items()}
before=snapshot();state=json.loads((OUT/'fresh_isolated_replay_v3.json').read_text());lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean'
assert hashlib.sha256(lean.read_bytes()).hexdigest()==state['context']['compiler_sha256']
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(ROOT/'LonelyRunnerFresh/build')]+state['external_paths'])
cmd=[str(lean),'batch5_reference_2941_v1.lean'];log=OUT/'batch5_reference_2941_v1.log';start=time.monotonic()
try:
    with log.open('w') as stream:r=subprocess.run(cmd,cwd=OUT,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
    rc=r.returncode;status='inspected_reference_artifact' if rc==0 else 'reference_probe_failed'
except subprocess.TimeoutExpired:rc=None;status='reference_probe_timeout'
after=snapshot();text=log.read_text();imports=[json.loads(line[len('AUDIT_IMPORT '):])['module'] for line in text.splitlines() if line.startswith('AUDIT_IMPORT ')]
axs=[{'declaration':name,'axioms':[a.strip() for a in ax.split(',') if a.strip()]} for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)]
report={'status':status,'recorded_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'command':cmd,'exit_code':rc,'seconds':round(time.monotonic()-start,3),'LEAN_PATH':env['LEAN_PATH'],'reference_inputs_before':before,'reference_inputs_after':after,'input_drift':[m for m in paths if before[m]!=after[m]],'baseline_source_drift':[m for m,v in before.items() if v['source_sha256']!=v['baseline_sha256']],'actual_fresh_imports':sorted(imports),'unhashed_actual_imports':sorted(set(imports)-set(paths)),'expected_not_imported':sorted(set(paths)-set(imports)),'axiom_footprints':axs,'unexpected_axioms':[a for a in axs if set(a['axioms'])-{'propext','Classical.choice','choice','Quot.sound'}],'boundary':'Current reference compiled artifact only. Does not attest which historical run passed, current source/binary identity, fresh source replay, or universal tranche membership/coverage. Conditional membership premise preserved in printed type.'}
(OUT/'batch5_reference_2941_probe_v1.json').write_text(json.dumps(report,indent=2));print(json.dumps({k:v for k,v in report.items() if not k.startswith('reference_inputs') and k not in ['actual_fresh_imports','LEAN_PATH']},indent=2))
assert status=='inspected_reference_artifact' and not report['input_drift'] and not report['unhashed_actual_imports'] and not report['expected_not_imported'] and len(axs)==1
