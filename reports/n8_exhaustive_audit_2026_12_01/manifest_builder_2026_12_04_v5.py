"""Offline source manifests. No Lean elaboration or check execution.

The census handles ordinary line-based declaration heads, namespaces, sections,
and modifiers in this corpus. Unsupported heads raise rather than disappear.
Generated auxiliaries/structure fields are not independent explicit declarations.
Anonymous instance inference is deliberately bounded; see evaluator census.

CLI: python3 -B manifest_builder_2026_12_04_v5.py --source <file.lean> --output <manifest.json>
The output must be a new file inside this script's task directory. Imports are
resolved beside the source and in the workspace LonelyRunnerFresh source tree.
Kind selection is unchanged from round 2: a file containing only imports and
#print axioms commands is common_import; every other file uses the module census.
For a file that fits neither kind cleanly, the bounded census raises on unsupported
heads or ambiguous defining sources rather than guessing; it is not a syntax validator.
"""
from pathlib import Path
from functools import lru_cache
import re
from zcode_verdict_eval_2026_12_04_v3 import source_manifest, mask_comments_strings
source_manifest = lru_cache(maxsize=None)(source_manifest)

@lru_cache(maxsize=None)
def source_text(path):
    return mask_comments_strings(Path(path).read_text())

IMPORT = re.compile(r'^import\s+([\w.]+(?:\s+[\w.]+)*)\s*$')
PRINT_COMMAND = re.compile(r'^#print\s+axioms\s+([\w.\u0080-\uffff]+)\s*$')


def source_path(module, directory, fresh_root):
    candidates = [Path(directory)/(module+'.lean'), Path(fresh_root)/(module.replace('.', '/')+'.lean')]
    return next((p for p in candidates if p.is_file()), None)


@lru_cache(maxsize=None)
def imports(source):
    return [name for line in source_text(source).splitlines()
            if (m := IMPORT.fullmatch(line.strip())) for name in m[1].split()]


def build_manifest(source, directory, fresh_root):
    source = Path(source)
    lines = [s for line in source_text(source).splitlines() if (s := line.strip())]
    common = all(IMPORT.fullmatch(s) or PRINT_COMMAND.fullmatch(s) for s in lines)
    if not common:
        return source_manifest(source)
    names = list(dict.fromkeys(m[1] for s in lines if (m := PRINT_COMMAND.fullmatch(s))))
    # Follow source import edges, never log names or the recorded axiom rows.
    closure, pending = {}, imports(source)
    while pending:
        mod = pending.pop()
        if mod in closure: continue
        path = source_path(mod, directory, fresh_root)
        closure[mod] = path
        if path: pending.extend(imports(path))
    declarations = []
    for name in names:
        candidates = []
        for mod, path in closure.items():
            if path is None: continue
            # Only census potential defining sources. Imported libraries may
            # contain syntax outside this deliberately bounded text census.
            raw = source_text(path)
            short = name.rsplit('.', 1)[-1]
            if not re.search(r'\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+'+re.escape(short)+r'(?=\s|[:({\[])', raw): continue
            for d in source_manifest(path)['declarations']:
                if d['name'] == name and not d['private']:
                    candidates.append(mod)
        reachable = bool(candidates)
        if not candidates:
            # A failed common source may print a real declaration whose module
            # it forgot to import. Keep that name expected (so its absent print
            # fails), identify its source, and record the missing import edge.
            for path in sorted(Path(directory).glob('*.lean')):
                if path.stem in closure: continue
                raw = source_text(path)
                if not re.search(r'\b(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+'+re.escape(short)+r'(?=\s|[:({\[])', raw): continue
                if any(d['name'] == name and not d['private'] for d in source_manifest(path)['declarations']):
                    candidates.append(path.stem)
        if len(candidates) != 1:
            raise ValueError(f'{source.name}: printed imported name {name} has {len(candidates)} defining sources in import closure: {candidates}')
        declarations.append({'name': name, 'private': False, 'source_module': candidates[0], 'source_module_in_import_closure': reachable})
    return {'kind': 'common_import', 'declarations': declarations, 'imports': imports(source), 'source_census_notes': []}


def main():
    import argparse
    import json
    import sys
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    a = ap.parse_args()
    task = Path(__file__).resolve().parent
    try:
        output = a.output.resolve()
        if not output.is_relative_to(task):
            raise ValueError('output must be inside the task directory')
        manifest = build_manifest(a.source.resolve(), a.source.resolve().parent,
                                  task.parent.parent.parent.parent/'LonelyRunnerFresh')
        with output.open('x') as stream:
            json.dump(manifest, stream, indent=2)
            stream.write('\n')
    except (OSError, ValueError) as exc:
        print(f'{type(exc).__name__}: {exc}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__': raise SystemExit(main())
