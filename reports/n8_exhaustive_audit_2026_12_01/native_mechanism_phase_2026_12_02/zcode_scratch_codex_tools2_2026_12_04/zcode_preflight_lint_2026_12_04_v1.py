"""Read-only raw import-line lint, including lines inside comments.

Reports missing source modules, not dependency validity. Mathlib is reported if
absent from the two requested source roots, but marked checker-exempt because
check_native_module_v1.py explicitly skips it. No compiler/checker is invoked.
Exit: 0 no hits, 1 hits, 2 input/IO error. JSON on stdout.
"""
import argparse
import json
from pathlib import Path
import re

TASK = Path(__file__).resolve().parent
D = TASK.parent
ROOT = D.parent.parent.parent


def lint(source, directory=D, fresh_root=ROOT/'LonelyRunnerFresh'):
    hits = []
    for number, line in enumerate(Path(source).read_text().splitlines(), 1):
        if not re.match(r'^import(?:\s|$)', line): continue
        missing = []
        for module in line[len('import'):].split():
            local = Path(directory)/(module+'.lean')
            fresh = Path(fresh_root)/(module.replace('.', '/')+'.lean')
            if not local.is_file() and not fresh.is_file():
                missing.append({'module': module, 'report_candidate': str(local),
                                'fresh_candidate': str(fresh), 'checker_exempt': module == 'Mathlib'})
        if missing:
            hits.append({'source': str(Path(source).resolve()), 'line': number, 'text': line,
                         'canonical_checker_reads_line': line.startswith('import '), 'missing_modules': missing})
    return hits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sources', nargs='*', type=Path)
    ap.add_argument('--all-d', action='store_true', help='All immediate *.lean in --directory')
    ap.add_argument('--directory', type=Path, default=D)
    ap.add_argument('--fresh-root', type=Path, default=ROOT/'LonelyRunnerFresh')
    a = ap.parse_args()
    paths = sorted(set(a.sources) | (set(a.directory.glob('*.lean')) if a.all_d else set()))
    if not paths: ap.error('give a source or --all-d')
    try:
        hits = [h for p in paths for h in lint(p, a.directory, a.fresh_root)]
    except OSError as exc:
        print(json.dumps({'error': str(exc)})); return 2
    print(json.dumps({'source_count': len(paths), 'hit_lines': len(hits), 'hits': hits}, indent=2))
    return int(bool(hits))


if __name__ == '__main__': raise SystemExit(main())
