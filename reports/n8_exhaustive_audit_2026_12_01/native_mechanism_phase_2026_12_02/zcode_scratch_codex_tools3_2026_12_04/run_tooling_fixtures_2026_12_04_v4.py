"""Offline v3 regressions; exclusive-create outputs in this task only.

Round-1 expectations are unchanged. Local expected_declarations_v3.json files
add explicit module kind; the original copied manifests remain alongside them.
Round-2 inputs and all expected values are unchanged.
"""
import sys
sys.dont_write_bytecode = True
import itertools
import json
from pathlib import Path
import subprocess
from zcode_verdict_eval_2026_12_04_v3 import evaluate, source_manifest
from manifest_builder_2026_12_04_v5 import build_manifest

TASK = Path(__file__).resolve().parent


def run_case(suite, root, case, manifest_name):
    p = root / case.get('directory', case['case'])
    args = [p/'Fixture.check_v1.json', p/'Fixture.check_v1.log', p/'Fixture.lean', p/manifest_name]
    result = evaluate(*args)
    command = [sys.executable, '-B', str(TASK/'zcode_verdict_eval_2026_12_04_v3.py')]
    for key, value in zip(('record', 'log', 'source', 'manifest'), args):
        command.extend(['--'+key, str(value)])
    proc = subprocess.run(command, capture_output=True, text=True)
    expected = case.get('expected', case.get('expected_verdict'))
    expected_exit = {'PASS': 0, 'FAIL': 1, 'EVALUATOR_ERROR': 2}[expected]
    reason = case.get('reason_contains')
    matched = (result['verdict'] == expected and proc.returncode == expected_exit
               and json.loads(proc.stdout) == result
               and (not reason or any(reason in s for s in result['failure_reasons']+result['evaluator_errors'])))
    if 'expected_compiler_outcome' in case:
        matched &= result['compiler_outcome'] == case['expected_compiler_outcome']
    return dict(suite=suite, case=case['case'], expected=expected, actual=result['verdict'],
                expected_exit=expected_exit, actual_exit=proc.returncode, matched=matched, result=result)


def run():
    rows = []
    r1 = TASK/'fixtures_round1_2026_12_04_v3'
    for c in json.loads((r1/'manifest_2026_12_04_v1.json').read_text())['cases']:
        rows.append(run_case('round1', r1, c, 'expected_declarations_v3.json'))
    for suite, folder in [('round2', 'fixtures_round2_2026_12_04_v3'), ('round3', 'fixtures_2026_12_04_v3')]:
        root = TASK/folder
        for c in json.loads((root/'cases.json').read_text()):
            rows.append(run_case(suite, root, c, 'manifest.json'))
    names = ['Forms.'+n for n in ('t','l','d','nd','a','named','pd','pa','pi')]
    census = source_manifest(TASK/'fixtures_round2_2026_12_04_v3/all_forms/Fixture.lean')
    actual = [d['name'] for d in census['declarations']]
    rows.append(dict(suite='round2', case='all_forms_source_census', expected=names, actual=actual,
                     matched=actual == names and [d['name'] for d in census['declarations'] if d['private']] == names[-3:]))
    # Reuse the exact round-2 helper without running the consistency tool.
    sys.path.append(str(TASK.parent/'zcode_scratch_codex_tools2_2026_12_04'))
    from run_consistency_fixtures_2026_12_04_v2 import fixture_exit
    for bits in itertools.product((False, True), repeat=3):
        actual = fixture_exit([{'matched': b} for b in bits])
        expected = 0 if all(bits) else 1
        rows.append(dict(suite='round2', case='exit_truth_table_'+''.join(str(int(b)) for b in bits),
                         expected=expected, actual=actual, matched=expected == actual))
    builder = TASK/'manifest_builder_2026_12_04_v5.py'
    for module in ['IntegratedNativeResultsV42', 'IntegratedNativeResultsV43', 'IntegratedNativeResultsV44',
                   'IntegratedNativeResultsV45', 'ZCodeTailCanonicalHandoversDec4V4',
                   'TailFreshOutsiderYClearMActiveNRawJoinDec4V4']:
        source = TASK.parent/(module+'.lean')
        output = TASK/(module+'.manifest_2026_12_04_v3.json')
        proc = subprocess.run([sys.executable, '-B', str(builder), '--source', str(source), '--output', str(output)], capture_output=True, text=True)
        expected = 'common_import' if module.startswith('Integrated') else 'module'
        actual = json.loads(output.read_text()) if proc.returncode == 0 else {}
        api = build_manifest(source, TASK.parent, TASK.parent.parent.parent.parent/'LonelyRunnerFresh')
        rows.append(dict(suite='builder', case=module, expected=expected, actual=actual.get('kind'),
                         matched=proc.returncode == 0 and actual == api and actual['kind'] == expected,
                         stderr=proc.stderr))
    # Unsupported declaration syntax must surface, with no output created.
    source = TASK/'builder_unsupported_2026_12_04_v3.lean'
    with source.open('x') as stream:
        stream.write('theorem\n')
    output = TASK/'builder_unsupported_2026_12_04_v3.json'
    proc = subprocess.run([sys.executable, '-B', str(builder), '--source', str(source), '--output', str(output)], capture_output=True, text=True)
    rows.append(dict(suite='builder', case='unsupported_head', expected=2, actual=proc.returncode,
                     matched=proc.returncode == 2 and not output.exists() and 'unsupported declaration' in proc.stderr))
    # Existing outputs must be refused without changing their bytes.
    output = TASK/'IntegratedNativeResultsV42.manifest_2026_12_04_v3.json'
    before = output.read_bytes()
    proc = subprocess.run([sys.executable, '-B', str(builder), '--source', str(TASK.parent/'IntegratedNativeResultsV42.lean'), '--output', str(output)], capture_output=True, text=True)
    rows.append(dict(suite='builder', case='exclusive_output', expected=2, actual=proc.returncode,
                     matched=proc.returncode == 2 and output.read_bytes() == before and 'FileExistsError' in proc.stderr))
    report = {'matched': sum(r['matched'] for r in rows), 'total': len(rows), 'rows': rows}
    with (TASK/'fixture_results_2026_12_04_v3.json').open('x') as stream:
        json.dump(report, stream, indent=2); stream.write('\n')
    with (TASK/'fixture_table_2026_12_04_v3.txt').open('x') as stream:
        stream.write('suite\tcase\texpected\tactual\tmatched\n')
        for r in rows:
            stream.write('\t'.join(str(r[k]) for k in ('suite','case','expected','actual','matched'))+'\n')
    print(json.dumps({k: report[k] for k in ('matched','total')}))
    return 0 if all(r['matched'] for r in rows) else 1


if __name__ == '__main__': raise SystemExit(run())
