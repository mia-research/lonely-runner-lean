"""Reproduce v1's rerun failure with its output path redirected inside this task.
Only the read-only consistency tool is executed. Round-1 inputs stay immutable.
"""
import hashlib
import json
from pathlib import Path
import runpy

TASK = Path(__file__).resolve().parent
OLD = TASK.parent/'zcode_scratch_codex_tools_2026_12_04'/'run_consistency_fixtures_2026_12_04_v1.py'

def main():
    directory = TASK/'consistency_exit_reproduction_2026_12_04_v1'
    directory.mkdir(exist_ok=True)
    output = directory/'consistency_fixture_results_2026_12_04_v1.json'
    if not output.exists():
        with output.open('x') as f: f.write('Existing result sentinel; immutable.\n')
    before = hashlib.sha256(output.read_bytes()).hexdigest()
    main_v1 = runpy.run_path(str(OLD))['main']
    main_v1.__globals__['TASK'] = directory
    try:
        code = main_v1()
        report = {'unexpected_return': code}
    except FileExistsError as exc:
        frame = exc.__traceback__
        while frame and Path(frame.tb_frame.f_code.co_filename).resolve() != OLD.resolve(): frame = frame.tb_next
        data = frame.tb_frame.f_locals
        report = {'exception':type(exc).__name__, 'error':str(exc), 'output_path':str(output),
                  'cases':[{'case':r['case'],'expected_exit':r['expected_exit'],'actual_exit':r['actual_exit'],'matched':r['matched']} for r in data['rows']],
                  'input_hashes_unchanged':data['before']==data['after'],
                  'existing_output_unchanged':before==hashlib.sha256(output.read_bytes()).hexdigest(),
                  'explanation':'All fixture matches are computed before the exclusive output open; FileExistsError prevents reaching the return statement.'}
    print(json.dumps(report,indent=2))
    return 1

if __name__ == '__main__': raise SystemExit(main())
