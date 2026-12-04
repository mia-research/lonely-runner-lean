"""Read-only replay over D; all saved reports are new files inside this task."""
import sys
sys.dont_write_bytecode = True
from collections import Counter
import json
from pathlib import Path
from zcode_verdict_eval_2026_12_04_v2 import evaluate, sha
from manifest_builder_2026_12_04_v4 import build_manifest

TASK = Path(__file__).resolve().parent
D, R = TASK.parent, TASK.parent.parent


def save(name, value):
    with (TASK/name).open('x') as stream:
        json.dump(value, stream, indent=2); stream.write('\n')


def run():
    records = sorted(D.glob('*.check_v1.json'))
    summaries = sorted(R.glob('ZCODE_ROOT_CHECK_*.json'))
    paths = set(summaries) | set(D.glob('*.lean')) | set((R.parent.parent/'LonelyRunnerFresh').rglob('*.lean'))
    for rec in records:
        mod = rec.name.removesuffix('.check_v1.json')
        paths.update([rec, D/f'{mod}.lean', D/f'{mod}.check_v1.log', D/f'{mod}.olean'])
    before = {str(p): sha(p) if p.exists() else None for p in sorted(paths)}
    statuses = {}
    for path in summaries:
        data = json.loads(path.read_text())
        for mod, entry in data.get('results', {}).items():
            statuses.setdefault(mod, []).append({'file':path.name, 'status':entry.get('status'), 'entry':entry})
    rows, disagreements, manifests = [], [], {}
    for rec in records:
        mod = rec.name.removesuffix('.check_v1.json')
        source = D/f'{mod}.lean'
        try:
            manifest = build_manifest(source, D, R.parent.parent/'LonelyRunnerFresh')
            result = evaluate(rec, D/f'{mod}.check_v1.log', source, manifest)
        except (OSError, ValueError) as exc:
            manifest = {'declarations': [], 'census_error':str(exc)}
            result = {'verdict':'EVALUATOR_ERROR','compiler_outcome':'UNKNOWN','failure_reasons':[], 'evaluator_errors':[str(exc)]}
        manifests[mod] = manifest
        root = statuses.get(mod, [])
        row = {'module':mod, **result, 'root_statuses':root, 'source_census_notes':manifest.get('source_census_notes',[])}
        rows.append(row)
        for historical in root:
            if historical['status'] == result['verdict']: continue
            entry = historical['entry']
            if historical['status'] == 'FAIL' and result['verdict'] == 'PASS' and entry.get('exit_code') == 0 and entry.get('nonstandard_axioms'):
                reason = 'Root recorded comma-containing standard axiom lists as nonstandard; exact comma splitting leaves only permitted axioms. Current source/log/output hashes match, and all fully qualified declarations have prints.'
            elif historical['status'] == 'SKIPPED':
                reason = 'Historical scheduling skip (predecessor did not pass); a later real check record now exists. This is a scheduling status, not a compiler/evaluator FAIL.'
            elif historical['status'] == 'REFUSED':
                reason = 'Historical runner refused existing check outputs; evaluator reads those existing records.'
            else:
                reason = '; '.join(result['failure_reasons']+result['evaluator_errors']) or 'Historical root status differs from evaluation of current recorded artifacts.'
            disagreements.append({'module':mod,'root_file':historical['file'],'root_status':historical['status'],'evaluator_verdict':result['verdict'],'reason':reason})
    after = {str(p):sha(p) if p.exists() else None for p in sorted(paths)}
    changed = [p for p in before if before[p] != after[p]]
    report = {'record_count':len(records),'counts':dict(Counter(r['verdict'] for r in rows)),
              'root_summary_files':[p.name for p in summaries], 'disagreements':disagreements,
              'read_only_input_hashes_unchanged':not changed,'changed_inputs':changed,'rows':rows}
    save('replay_source_manifests_2026_12_04_v4.json', manifests)
    save('replay_results_2026_12_04_v4.json',report)
    save('replay_input_hashes_2026_12_04_v4.json',before)
    with (TASK/'replay_table_2026_12_04_v4.txt').open('x') as stream:
        stream.write('module\tevaluator verdict\troot recorded statuses\treasons\n')
        for row in rows:
            stream.write('\t'.join([row['module'],row['verdict'], '; '.join(f"{s['file']}:{s['status']}" for s in row['root_statuses']) or '(none)', '; '.join(row['failure_reasons']+row['evaluator_errors'])])+'\n')
        stream.write('\nDISAGREEMENTS\nmodule\tevaluator\troot status\troot file\treason\n')
        for row in disagreements:
            stream.write('\t'.join(row[k] for k in ('module','evaluator_verdict','root_status','root_file','reason'))+'\n')
    print(json.dumps({k:report[k] for k in ('record_count','counts','disagreements','read_only_input_hashes_unchanged')},indent=2))


if __name__ == '__main__': run()
