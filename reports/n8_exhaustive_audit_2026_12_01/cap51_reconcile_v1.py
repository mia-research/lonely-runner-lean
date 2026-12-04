"""Read-only cap51 manifest/provenance audit; never runs extraction or Lean."""
from pathlib import Path
import collections, datetime, hashlib, json, re, sqlite3, subprocess, sys

sys.set_int_max_str_digits(0)
ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
OUT = ROOT/'reports/n8_exhaustive_audit_2026_12_01'
DATA = ROOT/'LonelyRunnerFresh/Fresh/TailW/cap51'
EXP = ROOT/'experiments/n8/tail_kernel_v1'
db = sqlite3.connect(OUT/'audit.sqlite')
baseline = dict(db.execute('select path,sha256 from files'))
records = []

def snapshot(p):
    b = p.read_bytes(); s = p.stat(); h = hashlib.sha256(b).hexdigest()
    records.append({'path':str(p),'sha256':h,'bytes':len(b),'mtime_ns':s.st_mtime_ns,
                    'matches_lean_census':baseline.get(str(p)) == h if str(p) in baseline else None})
    return b

names = {p.name for p in DATA.glob('*.lean')}
refs = set(); slices = []
for a in range(1,27):
    p = DATA/f'manifest_cap51_{a:02d}.json'
    if not p.exists():
        slices.append({'slice':a,'manifest':'absent','aggregate_exists':(DATA/f'Slice{a:02d}.lean').exists()})
        continue
    m = json.loads(snapshot(p)); expected = 0; issues = []; files = []
    for unit in m['chunks']:
        if unit['start'] != expected: issues.append(['segment_gap_or_overlap',unit['start'],expected])
        expected = unit['start'] + unit['count']
        for f in unit['files'] if unit.get('kind') == 'cut' else [unit]:
            files.append(f['file']); refs.add(f['file'])
            fp = DATA/f['file']
            if not fp.exists(): issues.append(['missing_file',f['file']]); continue
            src = snapshot(fp).decode()
            if f['thm'] not in src: issues.append(['missing_named_theorem',f['file']])
            if unit.get('kind') == 'cut' and hex(f['code']) not in src:
                issues.append(['cut_code_mismatch',f['file']])
    if expected != m['roots']: issues.append(['final_count',expected,m['roots']])
    if m['fails']: issues.append(['declared_failures',len(m['fails'])])
    slices.append({'slice':a,'manifest':'present','roots':m['roots'],'total_leaves':m['total_leaves'],
                   'units':len(m['chunks']),'certificate_files':len(files),'issues':issues,
                   'aggregate_exists':(DATA/f'Slice{a:02d}.lean').exists()})

for p in DATA.glob('Slice*.lean'): snapshot(p)
for p in sorted(EXP.iterdir()):
    if p.is_file() and (p.suffix in ['.py','.sh'] or 'cap51' in p.name or p.name in ['extract_s2_resume.log','extract_s2_v1.log','master_v4.log']): snapshot(p)

build = (EXP/'build_cap51_v1.tsv').read_text().splitlines()
jobs = (EXP/'jobs_cap51_partial_v1.txt').read_text().splitlines()
parsed=[]
for s in build:
    parts=s.split('\t')
    if len(parts)>=4: parsed.append({'source':parts[0],'rc':parts[1],'seconds':parts[2],'bad':parts[3]})
ps = subprocess.run(['ps','-axo','pid,ppid,etime,time,command'],capture_output=True,text=True,check=True).stdout
active=[s for s in ps.splitlines() if ('extract_width_v1.py cap51 2' in s or 'cap51_resume_v4.sh' in s or 'cap51_pipeline_v1.sh' in s or 'compile_batch_v1.sh' in s) and 'python3 -' not in s]
summary={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'static_manifest_reconciliation_not_Lean_replay', 'slices':slices,
 'current_certificate_files':len(names-{'Slice20.lean'}),'regular_chunks':sum(bool(re.fullmatch(r'S\d+C\d+\.lean',n)) for n in names),
 'cut_subtrees':sum(bool(re.fullmatch(r'S\d+R\d+P\d+\.lean',n)) for n in names),
 'manifest_referenced_files':len(refs),'unreferenced_lean':sorted(names-refs),
 'missing_referenced_files':sorted(refs-names),'roots_in_present_manifests':sum(s.get('roots',0) for s in slices),
 'leaves_in_present_manifests':sum(s.get('total_leaves',0) for s in slices),
 'lean_files_hash_changed_from_census':[r['path'] for r in records if r['matches_lean_census'] is False],
 'partial_job_count':len([s for s in jobs if s.strip() and not s.startswith('#')]),
 'build_log_rows':len(parsed),'build_log_unique_sources':len({r['source'] for r in parsed}),
 'build_log_nonzero_rc_or_bad':[r for r in parsed if r['rc']!='rc=0' or r['bad']!='bad=0'],
 'build_last_rows':parsed[-5:],'active_process_observation':active,
 'warning':'Build log is live historical evidence, not source/dependency-hashed replay. Process existence does not prove progress or eventual completion.'}
(OUT/'cap51_manifest_reconciliation_v1.json').write_text(json.dumps(summary,indent=2)+'\n')
(OUT/'cap51_evidence_manifest_v1.json').write_text(json.dumps(records,indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ['slices','active_process_observation']},indent=2))
