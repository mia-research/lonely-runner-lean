"""Read-only verdict evaluation. No compiler/checker execution; JSON on stdout.

Manifest module: {"kind": "module", "declarations": [{"name": "Namespace.name", "private": false}]}
Common import: {"kind": "common_import", "declarations":
[{"name": "Namespace.name", "source_module": "ImportedModule", "private": false}]}.
Both kinds require every listed name to be printed; unlisted prints FAIL.
Kind is mandatory and must be module or common_import.
Compiler error diagnostics fail regardless of the recorded exit code.
Private entries may specify defining_module; default is source.stem. A private
print is usable only from that defining source, with exact generated module,
numeric discriminator, and fully qualified logical name. No short-name fallback.
Exit status: PASS=0, FAIL=1, EVALUATOR_ERROR=2. Evaluator errors take precedence;
observed failure reasons and the independent compiler outcome remain available.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

STD = {"propext", "Classical.choice", "Quot.sound"}
PRINT = re.compile(r"^\s*'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms\.?)[ \t]*$", re.M)
ERROR_RE = re.compile(r": error(?: ?\([^\n)]*\))?:")
HASH = re.compile(r"[0-9a-f]{64}\Z")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def mask_comments_strings(text):
    """Preserve lines/columns, ignore nested block comments, line comments, strings."""
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2; continue
            if text.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2; continue
        elif string:
            if text[i] == '\\' and i+1 < len(text):
                out[i] = ' '; i += 1
                if text[i] != '\n': out[i] = ' '
                i += 1; continue
            if text[i] == '"': string = False
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = len(text)
            out[i:j] = ' ' * (j-i); i = j; continue
        elif text.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2; continue
        elif text[i] == '"':
            string = True
        else:
            i += 1; continue
        if text[i] != '\n': out[i] = ' '
        i += 1
    if depth or string: raise ValueError('unterminated source comment/string')
    return ''.join(out)


def source_manifest(source):
    """Text census for the ordinary namespace/section declaration syntax in D.

    This is not elaboration. Unsupported declaration heads raise an error rather
    than silently certifying an incomplete census. Named end mismatches in failed
    sources are retained as notes; they do not change names already encountered.
    """
    text = mask_comments_strings(Path(source).read_text())
    stack, namespace, decls, notes = [], '', [], []
    pending = ''
    for lineno, line in enumerate(text.splitlines(), 1):
        s = line.strip()
        s = re.sub(r'^(?:@\[[^\]]*\]\s*)+', '', s)
        m = re.match(r'^(namespace|section|noncomputable section)\b\s*([^\s]*)', s)
        if m:
            kind, name = m.groups(); stack.append((namespace, name))
            if kind == 'namespace':
                namespace = name[7:] if name.startswith('_root_.') else '.'.join(filter(None, [namespace, name]))
            continue
        m = re.match(r'^end(?:\s+(\S+))?\s*$', s)
        if m:
            if stack:
                namespace, opened = stack.pop()
                if m[1] and m[1] != opened: notes.append(f'line {lineno}: end {m[1]} closes {opened}')
            else: notes.append(f'line {lineno}: unmatched end')
            continue
        if re.fullmatch(r'(?:(?:private|protected|noncomputable|unsafe)\s*)+', s):
            pending += s + ' '; continue
        head = pending + s; pending = ''
        anon = re.fullmatch(r'((?:(?:private|noncomputable|unsafe)\s+)*)instance\s+\((\w+)\s*:\s*([\w.]+)\)\s*:\s*Decidable\s+\(([\w.]+)\s+\2\)\s*:=.*', head)
        if anon:
            # A bounded source-derived case, not log-derived naming. In Lean
            # 4.29.1 DeclNameGen: dependent binder type is omitted, fvar is
            # omitted, constants Decidable and the local predicate contribute.
            pred = anon[4]
            full_pred = '.'.join(filter(None, [namespace, pred]))
            if not any(d['name'] == full_pred for d in decls):
                raise ValueError(f'anonymous instance predicate is not local at line {lineno}')
            name = 'instDecidable' + pred.rsplit('.', 1)[-1][:1].upper() + pred.rsplit('.', 1)[-1][1:]
            full = '.'.join(filter(None, [namespace, name]))
            if any(d['name'] == full for d in decls):
                raise ValueError(f'anonymous instance name collision at line {lineno}')
            decls.append({'name': full, 'private': 'private' in anon[1].split(),
                          'form': 'instance', 'line': lineno, 'name_derivation': 'local dependent Decidable predicate; Lean 4.29.1 DeclNameGen'})
            continue
        m = re.match(r'^((?:(?:private|protected|noncomputable|unsafe)\s+)*)(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+([^\s(:{\[]+)', head)
        if m:
            name = m[3]
            if any(c in name for c in '«»'): raise ValueError(f'unsupported quoted name at line {lineno}')
            full = name[7:] if name.startswith('_root_.') else '.'.join(filter(None, [namespace, name]))
            decls.append({'name': full, 'private': 'private' in m[1].split(), 'line': lineno, 'form': ('noncomputable def' if m[2] == 'def' and 'noncomputable' in m[1].split() else m[2])})
        elif re.match(r'^(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\b', head):
            raise ValueError(f'unsupported declaration at line {lineno}')
    if stack: notes.append('unclosed namespace/section at end of source')
    return {'kind': 'module', 'declarations': decls, 'source_census_notes': notes}


def evaluate(record, log, source, manifest, output=None):
    record, log, source = map(Path, (record, log, source))
    output = Path(output) if output else source.with_suffix('.olean')
    result = {'verdict': 'EVALUATOR_ERROR', 'compiler_outcome': 'UNKNOWN',
              'compiler_exit_code': None, 'failure_reasons': [], 'evaluator_errors': [],
              'private_declarations': [], 'printed_declarations': []}
    errors, fails = result['evaluator_errors'], result['failure_reasons']
    try:
        r = json.loads(record.read_text())
        if not isinstance(r, dict): raise ValueError('record must be an object')
        code = r.get('exit_code')
        if type(code) is int or code == 'timeout':
            result['compiler_exit_code'] = code
            result['compiler_outcome'] = 'TIMEOUT' if code == 'timeout' else ('SUCCESS' if code == 0 else 'NONZERO_EXIT')
            if code != 0: fails.append('timeout' if code == 'timeout' else f'nonzero exit code: {code}')
        else: errors.append('record exit_code must be an integer or "timeout"')
        for key in ('source_sha256', 'log_sha256', 'output_sha256'):
            value = r.get(key)
            if key not in r or (not (key == 'output_sha256' and value is None) and not (isinstance(value, str) and HASH.fullmatch(value))):
                errors.append(f'malformed or missing record field: {key}')
        for key, path, missing_fail in [('source_sha256', source, False), ('log_sha256', log, True), ('output_sha256', output, True)]:
            if key not in r: continue
            expected = r[key]
            if path.exists():
                if sha(path) != expected: fails.append(f'{key} mismatch: {path.name}')
            elif key == 'output_sha256' and expected is None:
                pass  # Canonical failed/timeout record: no emitted output, no hash.
            elif missing_fail:
                fails.append(f'missing {"log" if key == "log_sha256" else "output"}: {path.name}')
            else: errors.append(f'missing source: {path}')
        if not log.exists() and not any(x.startswith('missing log:') for x in fails): fails.append(f'missing log: {log.name}')
        if code == 0 and r.get('output_sha256') is None: fails.append('successful compiler record has no output hash')
        if isinstance(manifest, (str, Path)): manifest = json.loads(Path(manifest).read_text())
        if 'kind' not in manifest: raise ValueError('missing manifest kind')
        kind = manifest['kind']
        if kind not in ('module', 'common_import'): raise ValueError(f'unknown manifest kind: {kind}')
        result['manifest_kind'] = kind
        declarations = manifest['declarations']
        if not isinstance(declarations, list): raise ValueError('manifest declarations must be a list')
        expected_names = {}
        for d in declarations:
            if not isinstance(d, dict) or not isinstance(d.get('name'), str) or not d['name'] or type(d.get('private', False)) is not bool:
                raise ValueError('malformed declaration manifest entry')
            if kind == 'common_import' and (not isinstance(d.get('source_module'), str) or not d['source_module'] or d.get('private')):
                raise ValueError('common_import entry needs source_module and must be public')
            if d['name'] in expected_names: raise ValueError(f'duplicate manifest declaration: {d["name"]}')
            expected_names[d['name']] = d
        text = log.read_text() if log.exists() else ''
        if 'sorryAx' in text: fails.append('sorryAx anywhere in log')
        for lineno, line in enumerate(text.splitlines(), 1):
            if ERROR_RE.search(line):
                fails.append(f'compiler error diagnostic at log line {lineno}: {line.strip()}')
        rows = list(PRINT.finditer(text))
        # A truncated or unrecognized print must never disappear silently.
        starts = list(re.finditer(r"^\s*'[^'\n]+'\s+(?:depends on axioms:|does not depend on any axioms)", text, re.M))
        if len(starts) != len(rows): errors.append('malformed/truncated axiom print in log')
        seen = set()
        for row in rows:
            printed, axioms = row.groups()
            name = printed
            if printed.startswith('_private.'):
                # Resolve by the exact module and full manifest name, never suffix alone.
                matches = [n for n, d in expected_names.items() if d.get('private') and
                           d.get('defining_module', source.stem) == source.stem and
                           re.fullmatch(r'_private\.' + re.escape(source.stem) + r'\.\d+\.' + re.escape(n), printed)]
                if len(matches) == 1: name = matches[0]
            seen.add(name)
            result['printed_declarations'].append({'printed_name': printed, 'manifest_name': name, 'axioms': sorted({a.strip() for a in (axioms or '').split(',') if a.strip()})})
            nonstd = {a.strip() for a in (axioms or '').split(',') if a.strip()} - STD
            if nonstd: fails.append(f'nonstandard axioms for {printed}: {", ".join(sorted(nonstd))}')
            if name not in expected_names: fails.append(f'printed name not in manifest: {printed}')
        for name, d in expected_names.items():
            if d.get('private'):
                local = d.get('defining_module', source.stem) == source.stem
                result['private_declarations'].append({'name': name, 'same_defining_file': local, 'printed': name in seen,
                    'note': 'Private names cannot be checked from another file; only exact same-file prints are usable.'})
                if not local:
                    errors.append(f'private declaration {name} cannot be checked from another file'); continue
            if name not in seen: fails.append(f'expected declaration has no print line: {name}')
    except (OSError, ValueError, KeyError, TypeError) as exc:
        errors.append(f'{type(exc).__name__}: {exc}')
    result['verdict'] = 'EVALUATOR_ERROR' if errors else ('FAIL' if fails else 'PASS')
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ('record', 'log', 'source', 'manifest'): ap.add_argument('--'+name, required=True)
    ap.add_argument('--output', help='Compiled artifact; default source path with .olean suffix')
    a = ap.parse_args()
    result = evaluate(a.record, a.log, a.source, a.manifest, a.output)
    print(json.dumps(result, indent=2))
    return {'PASS': 0, 'FAIL': 1, 'EVALUATOR_ERROR': 2}[result['verdict']]


if __name__ == '__main__': raise SystemExit(main())
