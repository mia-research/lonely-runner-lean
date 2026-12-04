"""Read-only consistency fixtures. JSON on stdout; rerunnable without report writes.
Process exit is 0 exactly when every case matches; 1 otherwise. Input hash
comparison is reported independently. --root supports relocated copies.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

TASK = Path(__file__).resolve().parent
R = TASK.parent.parent
TOOL = R/'zcode_consistency_check_2026_12_04_v2.py'
CASES = [
    ('A', [('ACTIVE_WORKFLOW','ACTIVE_WORKFLOW_BEFORE_ZCODE_common44_w01_2026_12_04.json'),
           ('CURRENT_STATE','CURRENT_STATE_BEFORE_ZCODE_common44_w01_2026_12_04.json'),
           ('ZCODE_CURRENT_RUN','NONE')], 1, 'no authoritative run record', []),
    ('B', [('ACTIVE_WORKFLOW','ACTIVE_WORKFLOW_BEFORE_ZCODE_common44_w01_fix_2026_12_04.json'),
           ('CURRENT_STATE','CURRENT_STATE_BEFORE_ZCODE_refusal_fixture_2026_12_04.json'),
           ('ZCODE_CURRENT_RUN','ZCODE_CURRENT_RUN_BEFORE_ZCODE_refusal_fixture_2026_12_04.json')],
           1, None, ['winddown_block_scoped','no_misspelled_winddown_key']),
    ('C', [], 0, None, [])]


def fixture_exit(rows):
    return 0 if all(r['matched'] for r in rows) else 1


def main():
    global R, TOOL
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root', type=Path, default=R, help='Read-only report root; permits running a copied runner')
    a = ap.parse_args()
    R = a.root.resolve()
    TOOL = R/'zcode_consistency_check_2026_12_04_v2.py'
    inputs = {TOOL, *(R/n for n in ('ZCODE_CURRENT_RUN.json','ACTIVE_WORKFLOW.json','CURRENT_STATE.json'))}
    inputs.update(R/n for _, overlays, *_ in CASES for _, n in overlays if n != 'NONE')
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    before = {str(p):sha(p) for p in sorted(inputs)}
    rows = []
    for name, overlays, exit_code, reason, failed in CASES:
        command = [sys.executable, '-B', str(TOOL)]
        for key, path in overlays:
            command.extend(['--overlay', f'{key}={R/path if path != "NONE" else "NONE"}'])
        proc = subprocess.run(command, capture_output=True, text=True)
        try: result = json.loads(proc.stdout)
        except ValueError: result = None
        matched = proc.returncode == exit_code and result is not None and (reason is None or reason in result.get('reason','')) and set(failed) <= set(result.get('failed_checks',[]))
        if name == 'C': matched = matched and result is not None and result.get('consistent') is True and result.get('failed_checks') == []
        rows.append(dict(case=name, command=command, expected_exit=exit_code, actual_exit=proc.returncode,
                         expected_reason_contains=reason, expected_failed_checks_include=failed, matched=matched,
                         result=result, stdout=proc.stdout, stderr=proc.stderr))
    after = {str(p):sha(p) for p in sorted(inputs)}
    report = {'tool':str(TOOL),'input_hashes_before':before,'input_hashes_unchanged':before==after,'cases':rows}
    print(json.dumps(report,indent=2))
    return fixture_exit(rows)


if __name__ == '__main__': raise SystemExit(main())
