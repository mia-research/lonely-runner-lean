"""Two sequential reference-only footprint probes, never campaign source acceptance."""
from pathlib import Path
import hashlib,json,os,re,sqlite3,subprocess,time,datetime
P=Path(__file__).resolve().parent;R=P.parents[1]
assert json.loads((P/'batch6_replay_progress_v1.json').read_text())['status']!='running'
assert not (P/'batch7_replay_progress_v1.json').exists()
C=sqlite3.connect(f'file:{P / "audit.sqlite"}?mode=ro',uri=True)
fresh=['Fresh.TailStrip49.smallSlowWidthCheck','Fresh.TailStrip49.slowCap51WidthCheck','Fresh.TailStrip49.stripCheck','Fresh.TailStrip49.twoFastWidthCheck','Fresh.TailStrip49.threeFastWidthCheck','Fresh.TailStrip49.bandClearPoint_of_slow_cap17','Fresh.TailStrip49.tailStrip49_clearPoint','Fresh.TailStrip49.bandClearPoint_of_twoFast','Fresh.TailStrip49.bandClearPoint_of_threeFast']
original=['joint_fine_cell_exists','theorem52_nonempty_structured','theorem52_nonempty_DI','theorem52_nonempty_ModDI','theorem101_DI','theorem111_ModDI','theorem121_LRC','theorem121_LRC_real']
configs=[('fresh',['Fresh.TailSlowWidth','Fresh.TailStrip49Checked','Fresh.TailTwoFast','Fresh.ReachUtcProof'],fresh+['Fresh.M4Cert.unrestricted_false'],'Fresh.',R/'LonelyRunnerFresh/build'),('original',['LonelyRunner.LRC.Theorem121_Main','LonelyRunner.LRC.Theorem52_Weyl'],original,'LonelyRunner.',R/'LonelyRunner/.lake/build/lib/lean')]
state=json.loads((P/'fresh_isolated_replay_v3.json').read_text());lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean';assert hashlib.sha256(lean.read_bytes()).hexdigest()==state['context']['compiler_sha256']
reports=[]
for surface,targets,names,prefix,build in configs:
 rows={m:(s,h,b) for m,s,h,b in C.execute('select module,path,sha256,olean_path from files where surface=?',(surface,))}
 im={m:[] for m in rows}
 for m,i in C.execute('select f.module,i.imported from files f join imports i on f.id=i.file_id where surface=?',(surface,)):
  if i in rows:im[m].append(i)
 closure=set();todo=list(targets)
 while todo:
  m=todo.pop()
  if m in closure:continue
  closure.add(m);todo.extend(im[m])
 def snapshot():
  return {m:dict(source=s,baseline_sha256=h,source_sha256=hashlib.sha256(Path(s).read_bytes()).hexdigest(),binary=b,binary_sha256=hashlib.sha256(Path(b).read_bytes()).hexdigest()) for m,(s,h,b) in rows.items() if m in closure}
 try:before=snapshot()
 except FileNotFoundError as e:
  reports.append(dict(surface=surface,status='missing_reference_input',error=str(e)));continue
 src='\n'.join('import '+m for m in targets)+'\nopen Lean Elab Command\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+'\n'.join('#print axioms '+n+'\n#check '+n for n in names)+'\nrun_cmd do\n  let env ← getEnv\n  for n in env.header.moduleNames do\n    if n.toString.startsWith "'+prefix+'" then\n      liftIO <| IO.println ("AUDIT_IMPORT " ++ (Json.mkObj [("module", toJson n.toString)]).compress)\n'

 if surface=='fresh':
  extra='''#print Fresh.MechDataBatch.M4CertSound
theorem N8Audit_legacyM4CertSound_impossible (n : Fin 7 → ℤ) : ¬Fresh.MechDataBatch.M4CertSound n := by
  intro h
  obtain ⟨rho,hpos,hfine,hchain⟩ := Fresh.M4Cert.unrestricted_false
  exact h rho _ _ _ _ hpos hfine hchain
#print axioms N8Audit_legacyM4CertSound_impossible
#check N8Audit_legacyM4CertSound_impossible
'''
  src=src.replace('run_cmd do',extra+'run_cmd do')
 script=P/f'batch7_reference_flags_{surface}_v2.lean';assert not script.exists();script.write_text(src)
 log=P/f'batch7_reference_flags_{surface}_v2.log';env=os.environ.copy();env['LEAN_PATH']=':'.join([str(build)]+state['external_paths']);start=time.monotonic()
 try:
  with log.open('w') as stream:result=subprocess.run([str(lean),script.name],cwd=P,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
  rc=result.returncode;status='inspected_reference_artifact' if rc==0 else 'reference_probe_failed'
 except subprocess.TimeoutExpired:rc=None;status='reference_probe_timeout'
 after=snapshot();text=log.read_text();actual=[json.loads(l[len('AUDIT_IMPORT '):])['module'] for l in text.splitlines() if l.startswith('AUDIT_IMPORT ')]
 footprints=[dict(declaration=n,axioms=[a.strip() for a in ax.split(',') if a.strip()]) for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)]
 report=dict(surface=surface,status=status,exit_code=rc,seconds=round(time.monotonic()-start,3),requested_declarations=names,reference_inputs_before=before,reference_inputs_after=after,input_drift=[m for m in closure if before[m]!=after[m]],baseline_source_drift=[m for m,v in before.items() if v['source_sha256']!=v['baseline_sha256']],actual_surface_imports=sorted(actual),unhashed_actual=sorted(set(actual)-closure),expected_not_imported=sorted(closure-set(actual)),axiom_footprints=footprints,nonstandard_axiom_footprints=[x for x in footprints if set(x['axioms'])-{'propext','Classical.choice','Quot.sound','choice'}],boundary='Reference artifacts only; nonstandard axioms reported as findings, not treated as a clean source pass. No source/binary identity, fresh acceptance or universal conclusion inferred; external package/toolchain artifacts trusted.')
 reports.append(report);print(json.dumps({k:v for k,v in report.items() if k not in ['reference_inputs_before','reference_inputs_after','actual_surface_imports']},indent=2),flush=True)
out=P/'batch7_reference_flags_probe_v2.json';assert not out.exists();out.write_text(json.dumps(dict(observed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),probes=reports),indent=2)+'\n')
