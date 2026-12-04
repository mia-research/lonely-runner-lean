"""Existing experimental source checked against reference dependencies, not clean closure replay."""
from pathlib import Path
import hashlib,json,os,re,sqlite3,subprocess,time,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
progress=json.loads((OUT/'batch4_replay_progress_v1.json').read_text())
assert progress['status']!='running', 'Wait for sole audit compiler to stop'
source=ROOT/'experiments/n8/obligation_audit_2026_11_11/BandCertSemantics.lean'
raw=source.read_bytes()
trailer=b'''\n-- Audit metadata only; original source bytes above are unchanged.\nopen Lean Elab Command\n#check Fresh.ObligationAudit.bandCertData_iff_clear\nrun_cmd do\n  let env \u2190 getEnv\n  for n in env.header.moduleNames do\n    if n.toString.startsWith "Fresh." then\n      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)\n'''.decode('unicode_escape').encode('utf-8')
copy=OUT/'batch4_band_semantics_recheck_v1.lean'
assert not copy.exists(), 'Preserve prior audit attempts'
copy.write_bytes(raw+trailer);assert copy.read_bytes()[:len(raw)]==raw
g=json.loads((OUT/'fresh_dependency_graph.json').read_text());closure=set();todo=['Fresh.BandNoCarve']
while todo:
    n=todo.pop()
    if n in closure:continue
    closure.add(n);todo.extend(g[n])
c=sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro',uri=True)
paths={m:(s,h,b) for m,s,h,b in c.execute("select module,path,sha256,olean_path from files where surface='fresh'") if m in closure}
def snapshot():
    return {m:{'source':s,'source_baseline_sha256':h,'source_current_sha256':hashlib.sha256(Path(s).read_bytes()).hexdigest(),'reference_binary':b,'reference_binary_sha256':hashlib.sha256(Path(b).read_bytes()).hexdigest()} for m,(s,h,b) in paths.items()}
before=snapshot();state=json.loads((OUT/'fresh_isolated_replay_v3.json').read_text())
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean';assert hashlib.sha256(lean.read_bytes()).hexdigest()==state['context']['compiler_sha256']
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(ROOT/'LonelyRunnerFresh/build')]+state['external_paths'])
cmd=[str(lean),copy.name];log=OUT/'batch4_band_semantics_recheck_v1.log';start=time.monotonic()
try:
    with log.open('w') as stream:r=subprocess.run(cmd,cwd=OUT,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
    rc=r.returncode;status='existing_source_checked_reference_dependencies' if rc==0 else 'source_recheck_failed'
except subprocess.TimeoutExpired:rc=None;status='source_recheck_timeout'
after=snapshot();text=log.read_text();imports=[]
for line in text.splitlines():
    if line.startswith('AUDIT_IMPORT '):imports.append(json.loads(line[len('AUDIT_IMPORT '):])['module'])
axs=[{'declaration':n,'axioms':[a.strip() for a in ax.split(',') if a.strip()]} for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)]
report={'status':status,'recorded_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':rc,'seconds':round(time.monotonic()-start,3),'command':cmd,'LEAN_PATH':env['LEAN_PATH'],'original_source':str(source),'original_source_sha256':hashlib.sha256(raw).hexdigest(),'original_source_changed':source.read_bytes()!=raw,'source_prefix_byte_identical':copy.read_bytes()[:len(raw)]==raw,'audit_copy_sha256':hashlib.sha256(copy.read_bytes()).hexdigest(),'metadata_trailer_sha256':hashlib.sha256(trailer).hexdigest(),'reference_inputs_before':before,'reference_inputs_after':after,'input_drift':[m for m in paths if before[m]!=after[m]],'actual_fresh_imports':sorted(imports),'unhashed_actual_imports':sorted(set(imports)-set(paths)),'expected_not_imported':sorted(set(paths)-set(imports)),'axiom_footprints':axs,'unexpected_axioms':[a for a in axs if set(a['axioms'])-{'propext','choice','Classical.choice','Quot.sound'}],'boundary':'Existing source proof re-elaborated against hashed reference dependencies. Not full clean local closure replay; no schema6-to5 composition, global band data, integration edit or proof closure inferred.'}
(OUT/'batch4_band_semantics_recheck_v1.json').write_text(json.dumps(report,indent=2))
print(json.dumps({k:v for k,v in report.items() if not k.startswith('reference_inputs') and k!='actual_fresh_imports'},indent=2))
assert status=='existing_source_checked_reference_dependencies' and not report['original_source_changed'] and not report['input_drift'] and not report['unhashed_actual_imports'] and not report['expected_not_imported'] and len(axs)==1 and not report['unexpected_axioms']
