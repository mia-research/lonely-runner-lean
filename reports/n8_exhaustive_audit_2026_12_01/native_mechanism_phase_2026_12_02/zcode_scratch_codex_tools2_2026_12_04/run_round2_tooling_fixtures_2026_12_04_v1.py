"""Read-only synthetic API/CLI regression fixtures. No Lean execution."""
import json
from pathlib import Path
import subprocess
import sys
from zcode_verdict_eval_2026_12_04_v2 import evaluate, source_manifest
from zcode_preflight_lint_2026_12_04_v1 import lint
from run_consistency_fixtures_2026_12_04_v2 import fixture_exit

TASK = Path(__file__).resolve().parent

def run():
    root = TASK/'fixtures_2026_12_04_v2'
    rows = []
    for c in json.loads((root/'cases.json').read_text()):
        p = root/c['case']
        args = [p/'Fixture.check_v1.json', p/'Fixture.check_v1.log', p/'Fixture.lean', p/'manifest.json']
        result = evaluate(*args)
        command = [sys.executable, '-B', str(TASK/'zcode_verdict_eval_2026_12_04_v2.py')]
        for key, value in zip(('record','log','source','manifest'), args): command.extend(['--'+key,str(value)])
        proc = subprocess.run(command, capture_output=True, text=True)
        cli = json.loads(proc.stdout)
        expected_exit = {'PASS':0,'FAIL':1,'EVALUATOR_ERROR':2}[c['expected']]
        rows.append({**c,'actual':result['verdict'],'expected_exit':expected_exit,'actual_exit':proc.returncode,
                     'matched':result['verdict']==c['expected'] and cli==result and proc.returncode==expected_exit,'result':result})
    census = source_manifest(root/'all_forms'/'Fixture.lean')
    expected_names = ['Forms.'+n for n in ('t','l','d','nd','a','named','pd','pa','pi')]
    rows.append({'case':'all_forms_source_census','expected':expected_names,'actual':[d['name'] for d in census['declarations']],
                 'matched':[d['name'] for d in census['declarations']]==expected_names and [d['name'] for d in census['declarations'] if d['private']]==expected_names[-3:]})
    import itertools
    for bits in itertools.product((False,True),repeat=3):
        actual=fixture_exit([{'matched':b} for b in bits]);expected=0 if all(bits) else 1
        rows.append({'case':'exit_truth_table_'+''.join(str(int(b)) for b in bits),'expected':expected,'actual':actual,'matched':expected==actual})
    return rows

if __name__ == '__main__':
    rows=run();print(json.dumps({'matched':sum(r['matched'] for r in rows),'total':len(rows),'results':rows},indent=2))
    raise SystemExit(0 if all(r['matched'] for r in rows) else 1)
