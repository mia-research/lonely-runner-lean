"""Offline delivery verification. All output files are exclusive new task files."""
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
from zcode_verdict_eval_2026_12_04_v2 import source_manifest, mask_comments_strings

TASK=Path(__file__).resolve().parent
OLD=TASK.parent/'zcode_scratch_codex_tools_2026_12_04'
R=TASK.parent.parent

def save(name,data):
    with (TASK/name).open('x') as f:json.dump(data,f,indent=2);f.write('\n')

def capture(script,stem,args=(),cwd=TASK,expected_exit=0):
    proc=subprocess.run([sys.executable,'-B',str(TASK/script),*map(str,args)],capture_output=True,text=True,cwd=cwd)
    with (TASK/(stem+'.txt')).open('x') as f:f.write(proc.stdout)
    data=json.loads(proc.stdout)
    save(stem+'.json',data)
    return {'script':script,'expected_exit':expected_exit,'actual_exit':proc.returncode,'stderr':proc.stderr,'matched':proc.returncode==expected_exit,'report':stem+'.json'},data

def main():
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    immutable=sorted(p for p in OLD.rglob('*') if p.is_file())
    before={str(p):sha(p) for p in immutable}
    commands=[]
    command,data=capture('run_verdict_fixtures_2026_12_04_v2.py','verdict_fixture_output_2026_12_04_v2');commands.append(command)
    command,data=capture('run_round2_tooling_fixtures_2026_12_04_v1.py','round2_fixture_output_2026_12_04_v1');commands.append(command)
    command,data=capture('run_consistency_fixtures_2026_12_04_v2.py','consistency_fixture_output_2026_12_04_v2');commands.append(command)
    command,data=capture('run_consistency_fixtures_2026_12_04_v2.py','consistency_fixture_repeat_output_2026_12_04_v2');commands.append(command)
    command,data=capture('reproduce_consistency_exit_2026_12_04_v2.py','consistency_exit_cause_2026_12_04_v2',expected_exit=1);commands.append(command)
    lint_paths=sorted(TASK.parent.glob('*.lean'))
    lint_before={str(p):sha(p) for p in lint_paths}
    command,data=capture('zcode_preflight_lint_2026_12_04_v1.py','preflight_lint_results_2026_12_04_v1',['--all-d'],expected_exit=1);commands.append(command)
    assert lint_before=={str(p):sha(p) for p in lint_paths}
    # Verify the original round-1 runner unchanged, injecting only its evaluator
    # dependency. This runs its original __main__, including its process exit.
    code="import sys,runpy;sys.path.insert(0,sys.argv[1]);import zcode_verdict_eval_2026_12_04_v2 as v;sys.modules['zcode_verdict_eval_2026_12_04_v1']=v;runpy.run_path(sys.argv[2],run_name='__main__')"
    proc=subprocess.run([sys.executable,'-B','-c',code,str(TASK),str(OLD/'run_verdict_fixtures_2026_12_04_v1.py')],capture_output=True,text=True)
    save('original_runner_under_v2_2026_12_04_v1.json',{'exit_code':proc.returncode,'result':json.loads(proc.stdout),'stderr':proc.stderr})
    assert proc.returncode==0 and json.loads(proc.stdout)['matched']==19
    cli=[]
    cases=json.loads((OLD/'fixtures_2026_12_04_v1'/'manifest_2026_12_04_v1.json').read_text())['cases']
    for c in cases:
        p=OLD/'fixtures_2026_12_04_v1'/c['directory']
        args=[]
        for flag,path in [('record',p/'Fixture.check_v1.json'),('log',p/'Fixture.check_v1.log'),('source',p/'Fixture.lean'),('manifest',p/'expected_declarations.json')]:args.extend(['--'+flag,str(path)])
        proc=subprocess.run([sys.executable,'-B',str(TASK/'zcode_verdict_eval_2026_12_04_v2.py'),*args],capture_output=True,text=True)
        verdict=json.loads(proc.stdout)['verdict']; expected={'PASS':0,'FAIL':1,'EVALUATOR_ERROR':2}[c['expected_verdict']]
        cli.append({'case':c['case'],'expected':c['expected_verdict'],'actual':verdict,'expected_exit':expected,'actual_exit':proc.returncode,'matched':verdict==c['expected_verdict'] and proc.returncode==expected})
    save('verdict_cli_results_2026_12_04_v2.json',cli)
    # A copied v2 runner has no dependence on cwd or an existing report file.
    copied=TASK/'consistency_relocated_2026_12_04_v2';copied.mkdir()
    with (copied/'run_consistency_fixtures_2026_12_04_v2.py').open('xb') as f:f.write((TASK/'run_consistency_fixtures_2026_12_04_v2.py').read_bytes())
    proc=subprocess.run([sys.executable,'-B',str(copied/'run_consistency_fixtures_2026_12_04_v2.py'),'--root',str(R)],capture_output=True,text=True,cwd=copied)
    save('consistency_relocated_results_2026_12_04_v2.json',{'expected_exit':0,'actual_exit':proc.returncode,'result':json.loads(proc.stdout),'stderr':proc.stderr})
    assert proc.returncode==0 and all(c['matched'] for c in json.loads(proc.stdout)['cases'])
    code="import runpy,sys;d=runpy.run_path(sys.argv[1]);f=d['main'];g=f.__globals__;cs=list(g['CASES']);n,o,e,r,x=cs[0];cs[0]=(n,o,0,r,x);g['CASES']=cs;sys.argv=[sys.argv[1],'--root',sys.argv[2]];raise SystemExit(f())"
    proc=subprocess.run([sys.executable,'-B','-c',code,str(TASK/'run_consistency_fixtures_2026_12_04_v2.py'),str(R)],capture_output=True,text=True)
    save('consistency_mismatch_exit_results_2026_12_04_v2.json',{'expected_exit':1,'actual_exit':proc.returncode,'injection':'Only A expected exit changed from 1 to 0 in memory','result':json.loads(proc.stdout),'stderr':proc.stderr})
    assert proc.returncode==1 and [c['matched'] for c in json.loads(proc.stdout)['cases']]==[False,True,True]
    # Independent line-head count across all replayed sources.
    census=[]
    for p in sorted(TASK.parent.glob('*.check_v1.json')):
        src=p.with_name(p.name.removesuffix('.check_v1.json')+'.lean')
        text=mask_comments_strings(src.read_text())
        expected=len(re.findall(r'^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\b',text,re.M))
        actual=len(source_manifest(src)['declarations'])
        census.append({'source':src.name,'expected':expected,'actual':actual,'matched':expected==actual})
    save('source_census_verification_2026_12_04_v2.json',census)
    after={str(p):sha(p) for p in immutable}
    summary={'commands':commands,'round1_inputs_unchanged':before==after,'round1_input_hashes':before,'lint_inputs_unchanged':True,'original_runner_matched':19,'original_runner_total':19,'cli_matched':sum(c['matched'] for c in cli),'cli_total':len(cli),'source_census_matched':sum(c['matched'] for c in census),'source_census_total':len(census),'consistency_repeated_exit':0,'consistency_relocated_exit':0,'injected_mismatch_exit':1}
    save('delivery_verification_2026_12_04_v1.json',summary)
    print(json.dumps({k:v for k,v in summary.items() if k!='round1_input_hashes'},indent=2))
    return 0 if all(c['matched'] for c in commands+cli+census) and before==after else 1

if __name__=='__main__':raise SystemExit(main())
