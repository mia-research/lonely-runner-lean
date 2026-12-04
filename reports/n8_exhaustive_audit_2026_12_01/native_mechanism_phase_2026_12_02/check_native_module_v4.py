"""Bounded checks of report-only Lean modules; audit imports and ledgers read-only."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, time

ap=argparse.ArgumentParser()
ap.add_argument('module')
ap.add_argument('--timeout',type=int,default=180)
args=ap.parse_args()
HERE=Path(__file__).resolve().parent
AUDIT=HERE.parent
ROOT=AUDIT.parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=AUDIT/'fresh_isolated_replay_v3.json'
manifest_hash=sha(manifest)
state=json.loads(manifest.read_text())
trust=json.loads((AUDIT/'external_trust_boundary_v1.json').read_text())
lean=Path(trust['lean_binary'])
assert sha(lean)==trust['lean_binary_sha256']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    assert subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip()==pkg['rev']
canonical={}
report={}
def choose_receipt_path(here, module):
    for version in ('v4', 'v3', 'v2', 'v1'):
        candidate=here/(module+f'.check_{version}.json')
        if candidate.exists():
            return candidate
    raise FileNotFoundError(f'no v4, v3, v2, or v1 check receipt for {module}')

def report_receipt(module):
    candidate=choose_receipt_path(HERE, module)
    return candidate,json.loads(candidate.read_text())

def validate(module):
    if module in canonical or module in report:return
    if module.startswith('Fresh.'):
        r=state['modules'][module]
        assert r['status']=='checked',module
        src=ROOT/'LonelyRunnerFresh'/(module.replace('.','/')+'.lean')
        out=AUDIT/'isolated_build'/(module.replace('.','/')+'.olean')
        assert sha(src)==r['source_sha256'] and sha(out)==r['output_sha256'],module
        canonical[module]={'source_sha256':sha(src),'output_sha256':sha(out)}
        for d,h in r.get('dependency_output_hashes',{}).items():
            validate(d)
            assert canonical[d]['output_sha256']==h
    else:
        src=HERE/(module+'.lean');out=HERE/(module+'.olean')
        record,r=report_receipt(module)
        assert r['exit_code']==0 and sha(src)==r['source_sha256'] and sha(out)==r['output_sha256']
        report[module]={'source_sha256':sha(src),'output_sha256':sha(out),
            'record_path':str(record),'record_sha256':sha(record)}
        validate_imports(src)
def validate_imports(src):
    for line in src.read_text().splitlines():
        if line.startswith('import '):
            for module in line[7:].split():
                if module=='Mathlib':continue
                validate(module)
src=HERE/(args.module+'.lean')
validate_imports(src)
source_hash=sha(src)
log=HERE/(args.module+'.check_v4.log')
out=HERE/(args.module+'.olean')
record=HERE/(args.module+'.check_v4.json')
assert not log.exists() and not out.exists() and not record.exists()
env=os.environ.copy()
env['LEAN_PATH']=':'.join([str(HERE),str(AUDIT/'isolated_build')]+state['external_paths'])
start=time.monotonic()
with log.open('w') as stream:
    try:
        code=subprocess.run([str(lean),str(src),'-o',str(out)],cwd=HERE,env=env,
            stdout=stream,stderr=subprocess.STDOUT,timeout=args.timeout).returncode
    except subprocess.TimeoutExpired:code='timeout'
elapsed=time.monotonic()-start
assert sha(src)==source_hash and sha(manifest)==manifest_hash
for m,r in canonical.items():
    assert sha(ROOT/'LonelyRunnerFresh'/(m.replace('.','/')+'.lean'))==r['source_sha256']
    assert sha(AUDIT/'isolated_build'/(m.replace('.','/')+'.olean'))==r['output_sha256']
for m,r in report.items():
    assert sha(HERE/(m+'.lean'))==r['source_sha256'] and sha(HERE/(m+'.olean'))==r['output_sha256']
    assert sha(Path(r['record_path']))==r['record_sha256']
text=log.read_text(errors='replace')
axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
record.write_text(json.dumps(dict(exit_code=code,elapsed_seconds=elapsed,source_sha256=source_hash,
    output_sha256=sha(out) if out.exists() else None,log_sha256=sha(log),axiom_rows=axioms,
    canonical_dependencies=canonical,report_dependencies=report,compiler_sha256=sha(lean),
    canonical_manifest_unchanged=True,
    trust_boundary='Checked local sources/output hashes; external pinned package/toolchain artifacts trusted.'),indent=2)+'\n')
print(text[-16000:])
print(record)
raise SystemExit(0 if code==0 else 1)
