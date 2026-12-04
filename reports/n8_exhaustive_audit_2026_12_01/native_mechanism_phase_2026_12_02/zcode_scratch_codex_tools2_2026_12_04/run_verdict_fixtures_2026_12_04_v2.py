"""Offline fixture runner; only reads fixture inputs and prints results."""
import sys
sys.dont_write_bytecode = True
import json
from pathlib import Path
from zcode_verdict_eval_2026_12_04_v2 import evaluate


def run():
    root = Path(__file__).resolve().parent.parent / 'zcode_scratch_codex_tools_2026_12_04' / 'fixtures_2026_12_04_v1'
    cases = json.loads((root/'manifest_2026_12_04_v1.json').read_text())['cases']
    results = []
    for c in cases:
        p = root/c['directory']
        actual = evaluate(p/'Fixture.check_v1.json', p/'Fixture.check_v1.log', p/'Fixture.lean', p/'expected_declarations.json')
        reason = c.get('reason_contains')
        match = actual['verdict'] == c['expected_verdict'] and actual['compiler_outcome'] == c['expected_compiler_outcome'] and (not reason or any(reason in s for s in actual['failure_reasons']+actual['evaluator_errors']))
        results.append(dict(case=c['case'], expected=c['expected_verdict'], actual=actual['verdict'], matched=bool(match), result=actual))
    return results


if __name__ == '__main__':
    rows = run()
    print(json.dumps({'matched':sum(r['matched'] for r in rows),'total':len(rows),'results':rows},indent=2))
    raise SystemExit(0 if all(r['matched'] for r in rows) else 1)
