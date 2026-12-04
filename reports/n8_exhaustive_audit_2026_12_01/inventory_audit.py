#!/usr/bin/env python3
"""Read-only project-source inventory and lexical audit; not a proof verdict."""
import bisect
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import time

ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
OUT = ROOT / 'reports/n8_exhaustive_audit_2026_12_01'
DB = OUT / 'audit.sqlite'
SURFACES = [
    ('fresh', ROOT / 'LonelyRunnerFresh/Fresh', 'Fresh'),
    ('original', ROOT / 'LonelyRunner/LonelyRunner', 'LonelyRunner'),
    ('nested_fresh', ROOT / 'LonelyRunner/LonelyRunnerFresh/Fresh', 'Fresh'),
]
SPECIAL = re.compile(r'''/-|--|r(?P<hashes>\#+)?"|"(?:\\.|[^"\\])*"|'(?:\\(?:u\{[0-9a-fA-F]+\}|.)|[^'\\\n])'|«[^»]*»''', re.S)
BLOCK = re.compile(r'/-|-/')
NON_NEWLINE = re.compile(r'[^\n]')
IMPORT = re.compile(r'(?m)^\s*(?:public\s+)?import\s+([^\n]+)')
DECL = re.compile(r'\b(theorem|lemma|def|abbrev|opaque|axiom|constant|structure|class|inductive)\s+([\w.\u0080-\uffff\u00b7\u2080-\u209f]+)', re.U)
RISK = re.compile(r'\b(sorry|admit|sorryAx|native_decide|axiom|constant|unsafe|implemented_by|extern)\b|Lean\.ofReduceBool|debug\.skipKernelTC|debug\.skipTC')
KERNEL_DECIDE = re.compile(r'\bdecide\s*\+\s*kernel\b')
OWED = re.compile(r'STANDING\s*:\s*OWED')


def mask_lean(text):
    """Mask comments and literals, retaining offsets and newlines; nested comments supported."""
    pieces = []
    pos = 0
    errors = []
    while True:
        m = SPECIAL.search(text, pos)
        if m is None:
            pieces.append(text[pos:])
            break
        pieces.append(text[pos:m.start()])
        token = m.group(0)
        end = m.end()
        if token == '/-':
            depth = 1
            while depth:
                n = BLOCK.search(text, end)
                if n is None:
                    errors.append(('unterminated_comment', m.start()))
                    end = len(text)
                    break
                depth += 1 if n.group(0) == '/-' else -1
                end = n.end()
        elif token == '--':
            nl = text.find('\n', end)
            end = len(text) if nl < 0 else nl
        elif token.startswith('r'):
            close = '"' + (m.group('hashes') or '')
            j = text.find(close, end)
            if j < 0:
                errors.append(('unterminated_raw_string', m.start()))
                end = len(text)
            else:
                end = j + len(close)
        pieces.append(NON_NEWLINE.sub(' ', text[m.start():end]))
        pos = end
    return ''.join(pieces), errors


def lexer_checks():
    cases = [
        ('/- sorry /- admit -/ native_decide -/ theorem ok : True := by trivial', []),
        ('def s := "sorry -- /- native_decide"\ntheorem a : True := by sorry', ['sorry']),
        ('def s := r###"/- sorry -/ " native_decide"###\naxiom x : True', ['axiom']),
        ("def c : Char := '\"'\n-- admit\ntheorem x : True := by trivial", []),
        ('def «sorry» := 1\nunsafe def x := 2', ['unsafe']),
        ('-- sorry\n/- first\n /- nested -/\nend -/\nnative_decide', ['native_decide']),
    ]
    for text, expected in cases:
        code, errors = mask_lean(text)
        assert not errors, errors
        assert len(code) == len(text)
        assert code.count('\n') == text.count('\n')
        assert RISK.findall(code) == expected, (text, RISK.findall(code), expected)
    code, errors = mask_lean('/- unfinished')
    assert errors and len(code) == len('/- unfinished')
    return len(cases) + 1


def atomic_json(name, obj):
    p = OUT / name
    temp = p.with_suffix(p.suffix + '.tmp')
    temp.write_text(json.dumps(obj, indent=2) + '\n')
    temp.replace(p)


def connect():
    con = sqlite3.connect(DB)
    con.executescript('''
    PRAGMA journal_mode=WAL;
    CREATE TABLE IF NOT EXISTS files (
      id INTEGER PRIMARY KEY, surface TEXT, module TEXT, path TEXT UNIQUE,
      sha256 TEXT, size INTEGER, mtime_ns INTEGER, lines INTEGER,
      declarations INTEGER, kernel_decides INTEGER, generated_hint INTEGER,
      olean_path TEXT, olean_size INTEGER, olean_mtime_ns INTEGER,
      source_newer_than_olean INTEGER, changed_during_read INTEGER, scan_seconds REAL);
    CREATE TABLE IF NOT EXISTS imports (file_id INTEGER, imported TEXT);
    CREATE TABLE IF NOT EXISTS flags (file_id INTEGER, kind TEXT, line INTEGER, context TEXT);
    CREATE TABLE IF NOT EXISTS declarations (file_id INTEGER, kind TEXT, raw_name TEXT, line INTEGER);
    CREATE TABLE IF NOT EXISTS owed (file_id INTEGER, line INTEGER, context TEXT);
    CREATE INDEX IF NOT EXISTS imports_file ON imports(file_id);
    CREATE INDEX IF NOT EXISTS flags_kind ON flags(kind);
    CREATE INDEX IF NOT EXISTS decl_name ON declarations(raw_name);
    ''')
    return con


def olean_for(surface, module):
    if surface == 'fresh':
        return ROOT / 'LonelyRunnerFresh/build' / (module.replace('.', '/') + '.olean')
    if surface == 'original':
        return ROOT / 'LonelyRunner/.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
    return ROOT / 'LonelyRunner/LonelyRunnerFresh/build' / (module.replace('.', '/') + '.olean')


def inventory():
    OUT.mkdir(parents=True, exist_ok=True)
    checks = lexer_checks()
    con = connect()
    work = []
    for surface, base, prefix in SURFACES:
        for path in sorted(base.rglob('*.lean')):
            module = prefix + '.' + '.'.join(path.relative_to(base).with_suffix('').parts)
            work.append((surface, path, module))
    initial_paths = [str(p) for _, p, _ in work]
    atomic_json('scope.json', {
        'root': str(ROOT), 'surfaces': [(a, str(b), c) for a, b, c in SURFACES],
        'initial_source_files': len(work), 'lexer_checks_passed': checks,
        'boundary': 'All current Lean source in these surfaces. Historical refs inventoried separately. External Lean/mathlib dependencies are pinned inputs, not independently re-proved.',
        'note': 'Static findings are candidates for dependency/semantic review, not proof failures. Existing oleans are not treated as source replay evidence.'})
    start = time.monotonic()
    done = 0
    skipped = 0
    total_bytes = 0
    for surface, path, module in work:
        t0 = time.monotonic()
        try:
            before = path.stat()
            raw = path.read_bytes()
            after = path.stat()
        except OSError as exc:
            atomic_json('read_error.json', {'path': str(path), 'error': str(exc)})
            raise
        digest = hashlib.sha256(raw).hexdigest()
        old = con.execute('SELECT id,sha256 FROM files WHERE path=?', (str(path),)).fetchone()
        if old and old[1] == digest:
            done += 1
            skipped += 1
            continue
        text = raw.decode('utf-8')
        code, errors = mask_lean(text)
        newlines = [m.start() for m in re.finditer('\n', text)]
        line_at = lambda offset: bisect.bisect_right(newlines, offset) + 1
        changed = int((before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns))
        op = olean_for(surface, module)
        ost = op.stat() if op.exists() else None
        decls = [(m.group(1), m.group(2), line_at(m.start())) for m in DECL.finditer(code)]
        flags = [(m.group(0), line_at(m.start()), text[max(0,m.start()-60):m.end()+100].replace('\n',' ')) for m in RISK.finditer(code)]
        flags += [(kind, line_at(at), text[at:at+100].replace('\n',' ')) for kind, at in errors]
        imps = []
        for m in IMPORT.finditer(code):
            imps += [(s,) for s in m.group(1).split() if re.fullmatch(r'[\w.]+', s)]
        owed = [(line_at(m.start()), text[m.start():m.start()+160].replace('\n',' ')) for m in OWED.finditer(text)]
        if old:
            fid = old[0]
            for table in ['imports','flags','declarations','owed']:
                con.execute(f'DELETE FROM {table} WHERE file_id=?', (fid,))
            con.execute('DELETE FROM files WHERE id=?', (fid,))
        cur = con.execute('''INSERT INTO files(surface,module,path,sha256,size,mtime_ns,lines,declarations,kernel_decides,generated_hint,olean_path,olean_size,olean_mtime_ns,source_newer_than_olean,changed_during_read,scan_seconds)
          VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)''', (
            surface,module,str(path),digest,len(raw),after.st_mtime_ns,text.count('\n')+1,len(decls),len(KERNEL_DECIDE.findall(code)),
            int(bool(re.search(r'generated|GENERATED|generator',text[:20000]))),str(op),ost.st_size if ost else None,
            ost.st_mtime_ns if ost else None,int(after.st_mtime_ns>ost.st_mtime_ns) if ost else None,changed,time.monotonic()-t0))
        fid = cur.lastrowid
        con.executemany('INSERT INTO imports VALUES (?,?)', [(fid,*r) for r in imps])
        con.executemany('INSERT INTO flags VALUES (?,?,?,?)', [(fid,*r) for r in flags])
        con.executemany('INSERT INTO declarations VALUES (?,?,?,?)', [(fid,*r) for r in decls])
        con.executemany('INSERT INTO owed VALUES (?,?,?)', [(fid,*r) for r in owed])
        done += 1
        total_bytes += len(raw)
        if done % 25 == 0 or done == len(work):
            con.commit()
            atomic_json('inventory_progress.json', {'phase':'static source scan','done':done,'total':len(work),'unchanged_skipped':skipped,'bytes_scanned_this_run':total_bytes,'seconds':round(time.monotonic()-start,2),'last_path':str(path),'status':'running'})
    con.commit()
    ending_paths = sorted(str(p) for _,b,_ in SURFACES for p in b.rglob('*.lean'))
    drift = {'added_since_start':sorted(set(ending_paths)-set(initial_paths)), 'removed_since_start':sorted(set(initial_paths)-set(ending_paths))}
    atomic_json('source_set_drift.json',drift)
    summary = {
        'files_by_surface':dict(con.execute('SELECT surface,COUNT(*) FROM files GROUP BY surface')),
        'source_bytes':con.execute('SELECT SUM(size) FROM files').fetchone()[0],
        'declarations_lexically_indexed':con.execute('SELECT COUNT(*) FROM declarations').fetchone()[0],
        'flags':dict(con.execute('SELECT kind,COUNT(*) FROM flags GROUP BY kind')),
        'files_without_olean':con.execute('SELECT COUNT(*) FROM files WHERE olean_size IS NULL').fetchone()[0],
        'sources_newer_than_existing_olean':con.execute('SELECT COUNT(*) FROM files WHERE source_newer_than_olean=1').fetchone()[0],
        'files_changed_during_read':con.execute('SELECT COUNT(*) FROM files WHERE changed_during_read=1').fetchone()[0],
        'owed_comments':con.execute('SELECT COUNT(*) FROM owed').fetchone()[0],
        'source_set_drift':drift,'seconds':round(time.monotonic()-start,2),
        'status':'static_scan_complete_not_proof_audit_complete'}
    atomic_json('inventory_summary.json',summary)
    atomic_json('inventory_progress.json', {'done':done,'total':len(work),'status':'complete','summary':'inventory_summary.json'})
    print(json.dumps(summary,indent=2),flush=True)
    con.close()


if __name__ == '__main__':
    inventory()
