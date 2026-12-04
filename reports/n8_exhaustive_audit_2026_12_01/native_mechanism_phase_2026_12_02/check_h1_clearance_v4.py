"""One bounded report-only Lean check, with canonical replay dependencies read-only."""
from pathlib import Path
import hashlib, json, os, subprocess, time

HERE=Path(__file__).resolve().parent
AUDIT=HERE.parent
ROOT=AUDIT.parent.parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest=AUDIT/'fresh_isolated_replay_v3.json'
manifest_hash=sha(manifest)
state=json.loads(manifest.read_text())
trust=json.loads((AUDIT/'external_trust_boundary_v1.json').read_text())
lean=Path(trust['lean_binary'])
assert sha(lean)==trust['lean_binary_sha256']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    head=subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
                                  'rev-parse','HEAD'],text=True).strip()
    assert head==pkg['rev'],pkg['name']
deps={}
def validate(module):
    if module in deps: return
    r=state['modules'][module]
    assert r['status']=='checked',module
    source=ROOT/'LonelyRunnerFresh'/(module.replace('.','/')+'.lean')
    output=AUDIT/'isolated_build'/(module.replace('.','/')+'.olean')
    assert sha(source)==r['source_sha256'],module
    assert sha(output)==r['output_sha256'],module
    deps[module]={'source_sha256':sha(source),'output_sha256':sha(output)}
    for d,h in r.get('dependency_output_hashes',{}).items():
        validate(d)
        assert deps[d]['output_sha256']==h,(module,d)
validate('Fresh.Localisation')
src=HERE/'H1HullClearanceV4.lean'
log=HERE/'H1HullClearanceV4.check_v1.log'
out=HERE/'H1HullClearanceV4.olean'
record=HERE/'H1HullClearanceV4.check_v1.json'
assert not log.exists() and not out.exists() and not record.exists()
env=os.environ.copy()
env['LEAN_PATH']=':'.join([str(AUDIT/'isolated_build')]+state['external_paths'])
start=time.monotonic()
with log.open('w') as stream:
    try:
        result=subprocess.run([str(lean),str(src),'-o',str(out)],cwd=HERE,env=env,
                              stdout=stream,stderr=subprocess.STDOUT,timeout=180)
        code=result.returncode
    except subprocess.TimeoutExpired:
        code='timeout'
elapsed=time.monotonic()-start
assert sha(manifest)==manifest_hash,'Canonical manifest changed during isolated read-only check'
for module,d in deps.items():
    assert sha(ROOT/'LonelyRunnerFresh'/(module.replace('.','/')+'.lean'))==d['source_sha256']
    assert sha(AUDIT/'isolated_build'/(module.replace('.','/')+'.olean'))==d['output_sha256']
record.write_text(json.dumps(dict(exit_code=code,elapsed_seconds=elapsed,
    source_sha256=sha(src),output_sha256=sha(out) if out.exists() else None,
    log_sha256=sha(log),compiler_sha256=sha(lean),dependency_evidence=deps,
    canonical_manifest_unchanged=True,
    trust_boundary='External pinned toolchain/package oleans trusted; local imports matched checked isolated source/output hashes.'),indent=2)+'\n')
print(log.read_text())
print(record)
raise SystemExit(0 if code==0 else 1)
