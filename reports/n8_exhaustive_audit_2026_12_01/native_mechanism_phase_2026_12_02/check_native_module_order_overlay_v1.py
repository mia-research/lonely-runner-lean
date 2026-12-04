"""One-module replay with a receipt-validated Fresh import overlay."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, time

ap=argparse.ArgumentParser()
ap.add_argument('module')
ap.add_argument('--support-sha',required=True)
ap.add_argument('--timeout',type=int,default=180)
args=ap.parse_args()

HERE=Path(__file__).resolve().parent
AUDIT=HERE.parent
ROOT=AUDIT.parent.parent
SUPPORT_DIR=ROOT/'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/NATIVE_ORDER_DEPENDENCY_CHECK_v2'
SUPPORT=SUPPORT_DIR/'NEWdependency_replay_v3.json'
SUPPORT_PLAN=SUPPORT_DIR/'dependency_plan_v1.json'
OLD_MANIFEST=AUDIT/'fresh_isolated_replay_v3.json'
TRUST_PATH=AUDIT/'external_trust_boundary_v1.json'
OVERLAY=HERE/(args.module+'.import_overlay_v1')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

assert SUPPORT.is_file(), f'approved dependency receipt is not present: {SUPPORT}'
support_hash=sha(SUPPORT)
assert support_hash==args.support_sha, 'dependency receipt SHA mismatch'
support=json.loads(SUPPORT.read_text())
assert support.get('status')=='passed' and support.get('scope')=='DEPENDENCIES_ONLY'
assert support.get('target_compiled') is False
assert sha(SUPPORT_PLAN)==support.get('plan_sha256')
assert support.get('plan_sha256')=='a37a8c69e01b41967f3a5e22ca2b9be5408a5f65aabf4f5f74543d5946435082'
assert support.get('target_source_sha256')=='17ba7c1963af4219e813ea4dc36b12f053957489e408b3d14a936b276d54f551'

manifest_hash=sha(OLD_MANIFEST)
trust_hash=sha(TRUST_PATH)
state=json.loads(OLD_MANIFEST.read_text())
trust=json.loads(TRUST_PATH.read_text())
lean=Path(trust['lean_binary'])
assert sha(lean)==trust['lean_binary_sha256']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    assert subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip()==pkg['rev']

source_root=ROOT/'LonelyRunnerFresh'
plan=json.loads(SUPPORT_PLAN.read_text())
plan_rows={r['module']:r for r in plan['module_records']}
canonical_rows=support['canonical_dependencies']
new_rows=support['new_dependencies']
staged_rows=support['staged_reused_outputs']
assert len(canonical_rows)==76 and len(new_rows)==22 and len(canonical_rows)+len(new_rows)==98
assert set(canonical_rows).isdisjoint(new_rows)
assert set(canonical_rows)|set(new_rows)==set(plan_rows)
support_rows={**canonical_rows,**new_rows}
assert set(staged_rows)==set(canonical_rows)

fresh_cache={}
report_cache={}
visiting=set()
def source_path(module):
    return source_root/(module.replace('.','/')+'.lean')
def output_path(root,module):
    return root/(module.replace('.','/')+'.olean')
def direct_imports(src):
    result=[]
    for line in src.read_text().splitlines():
        if line.startswith('import '): result.extend(line[7:].split())
    return result

def validate_fresh(module):
    if module in fresh_cache:return fresh_cache[module]
    if module in visiting:raise RuntimeError(f'import cycle detected: {module}')
    visiting.add(module)
    row= support_rows.get(module)
    src=source_path(module)
    if not src.is_file():raise FileNotFoundError(f'missing Fresh source: {src}')
    source_hash=sha(src)
    imports=direct_imports(src)
    direct_fresh={m for m in imports if m.startswith('Fresh.')}
    for m in imports:
        if m.startswith('Fresh.'):
            validate_fresh(m)
        elif m!='Mathlib' and not m.startswith('Mathlib.'):
            raise RuntimeError(f'unverified external namespace imported by {module}: {m}')

    if row is not None:
        plan_row=plan_rows[module]
        assert row.get('source_path')==str(src), f'{module}: support source path mismatch'
        assert row.get('source_sha256')==source_hash==plan_row['source_sha256'], f'{module}: source hash mismatch'
        declared=row.get('dependency_output_hashes',{})
        assert set(declared)==direct_fresh, f'{module}: support direct Fresh import set mismatch'
        for dep in direct_fresh:
            assert fresh_cache[dep]['output_sha256']==declared[dep], f'{module}: dependency output hash mismatch: {dep}'
        if module in canonical_rows:
            assert plan_row['disposition']=='reuse_checked_old_output'
            old=state['modules'].get(module)
            assert old and old.get('status')=='checked', f'{module}: old master status not checked'
            assert old.get('source_sha256')==source_hash
            out=Path(row['output_path'])
            assert out==Path(plan_row['old_output_path'])
            assert out==AUDIT/'isolated_build'/(module.replace('.','/')+'.olean')
            assert sha(out)==row['output_sha256']==old['output_sha256']==plan_row['output_sha256']
            assert old.get('dependency_output_hashes',{})==declared
            stage=staged_rows[module]
            staged=Path(stage['staged_path'])
            assert stage['original_path']==str(out) and stage['output_sha256']==row['output_sha256']
            assert staged==output_path(SUPPORT_DIR/'isolated_build',module)
            assert staged.is_symlink() and staged.resolve()==out.resolve() and sha(staged)==row['output_sha256']
        else:
            assert module in new_rows and plan_row['disposition']=='compile_to_new_output'
            assert row.get('status')=='passed' and row.get('exit_code')==0
            out=Path(row['output_path'])
            assert out==output_path(SUPPORT_DIR/'isolated_build',module)
            assert out.is_file() and sha(out)==row['output_sha256']
            log=Path(row['log_path'])
            assert log.is_file() and sha(log)==row['log_sha256']
            meta=SUPPORT_DIR/'module_metadata_v3'/(module.replace('.','_')+'.json')
            assert meta.is_file()
            mr=json.loads(meta.read_text())
            assert mr.get('status')=='passed' and mr.get('module')==module
            assert mr.get('source_sha256')==source_hash and mr.get('output_sha256')==row['output_sha256']
            assert mr.get('dependency_output_hashes',{})==declared
            assert mr.get('log_sha256')==row['log_sha256']
        actual_out_hash=row['output_sha256']
        actual_out_path=out
    else:
        # Additional Fresh imports are accepted only from the checked old master.
        old=state['modules'].get(module)
        assert old and old.get('status')=='checked', f'{module}: no checked support or old-master record'
        assert old.get('source_sha256')==source_hash, f'{module}: current source differs from old master'
        declared=old.get('dependency_output_hashes',{})
        assert set(declared)==direct_fresh, f'{module}: old-master direct Fresh import set mismatch'
        for dep in direct_fresh:
            assert fresh_cache[dep]['output_sha256']==declared[dep], f'{module}: old-master dependency hash mismatch: {dep}'
        out=AUDIT/'isolated_build'/(module.replace('.','/')+'.olean')
        assert out.is_file() and sha(out)==old.get('output_sha256'), f'{module}: old-master output mismatch'
        actual_out_hash=old['output_sha256']; actual_out_path=out

    result={'module':module,'source_path':str(src),'source_sha256':source_hash,
            'output_path':str(actual_out_path),'output_sha256':actual_out_hash,
            'dependency_output_hashes':{d:fresh_cache[d]['output_sha256'] for d in sorted(direct_fresh)}}
    fresh_cache[module]=result
    visiting.remove(module)
    return result

def choose_receipt_path(module):
    for version in ('v4','v3','v2','v1'):
        candidate=HERE/(module+f'.check_{version}.json')
        if candidate.exists():return candidate
    raise FileNotFoundError(f'no accepted v4/v3/v2/v1 report receipt for {module}')

def validate_report(module):
    if module in report_cache:return report_cache[module]
    if module in visiting:raise RuntimeError(f'report import cycle detected: {module}')
    visiting.add(module)
    src=HERE/(module+'.lean'); out=HERE/(module+'.olean')
    receipt_path=choose_receipt_path(module); rec=json.loads(receipt_path.read_text())
    assert rec.get('exit_code')==0 and src.is_file() and out.is_file()
    assert sha(src)==rec.get('source_sha256') and sha(out)==rec.get('output_sha256')
    rec_log=rec.get('log_path')
    if rec_log and rec.get('log_sha256'):
        lp=Path(rec_log); assert lp.is_file() and sha(lp)==rec['log_sha256']
    imports=direct_imports(src)
    for dep in imports:
        if dep.startswith('Fresh.'):
            validate_fresh(dep)
        elif dep=='Mathlib' or dep.startswith('Mathlib.'):
            continue
        else:
            validate_report(dep)
    result={'source_sha256':sha(src),'output_sha256':sha(out),
            'record_path':str(receipt_path),'record_sha256':sha(receipt_path),
            'direct_imports':imports}
    report_cache[module]=result; visiting.remove(module)
    return result

src=HERE/(args.module+'.lean')
assert src.is_file(), f'missing report source {src}'
for dep in direct_imports(src):
    if dep.startswith('Fresh.'):
        validate_fresh(dep)
    elif dep=='Mathlib' or dep.startswith('Mathlib.'):
        continue
    else:
        validate_report(dep)

source_hash=sha(src)
log=HERE/(args.module+'.check_v4.log')
out=HERE/(args.module+'.olean')
record=HERE/(args.module+'.check_v4.json')
assert not log.exists() and not out.exists() and not record.exists(), 'refusing to overwrite report outputs'
assert not OVERLAY.exists(), f'refusing to overwrite overlay directory: {OVERLAY}'
overlay_fresh={m:r for m,r in fresh_cache.items()}
OVERLAY.mkdir(mode=0o700)
for module,info in overlay_fresh.items():
    staged=output_path(OVERLAY,module)
    staged.parent.mkdir(parents=True,exist_ok=True)
    if staged.exists() or staged.is_symlink():raise FileExistsError(staged)
    original=Path(info['output_path'])
    assert original.is_file() and sha(original)==info['output_sha256']
    staged.symlink_to(original)
    assert staged.is_symlink() and staged.resolve()==original.resolve() and sha(staged)==info['output_sha256']

env=os.environ.copy()
env['LEAN_PATH']=':'.join([str(HERE),str(OVERLAY),*state['external_paths']])
start=time.monotonic()
with log.open('x') as stream:
    try:
        code=subprocess.run([str(lean),str(src),'-o',str(out)],cwd=HERE,env=env,
            stdout=stream,stderr=subprocess.STDOUT,timeout=args.timeout).returncode
    except subprocess.TimeoutExpired:code='timeout'
elapsed=time.monotonic()-start

assert sha(src)==source_hash
assert sha(SUPPORT)==support_hash and sha(SUPPORT)==args.support_sha
assert sha(SUPPORT_PLAN)==support.get('plan_sha256')
assert sha(OLD_MANIFEST)==manifest_hash and sha(TRUST_PATH)==trust_hash
for m,r in fresh_cache.items():
    assert sha(Path(r['source_path']))==r['source_sha256']
    assert sha(Path(r['output_path']))==r['output_sha256']
    staged=output_path(OVERLAY,m)
    assert staged.is_symlink() and staged.resolve()==Path(r['output_path']).resolve() and sha(staged)==r['output_sha256']
for m,r in report_cache.items():
    assert sha(HERE/(m+'.lean'))==r['source_sha256'] and sha(HERE/(m+'.olean'))==r['output_sha256']
    assert sha(Path(r['record_path']))==r['record_sha256']
text=log.read_text(errors='replace')
axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
for pkg in trust['package_pins']['packages']:
    assert subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip()==pkg['rev']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
with record.open('x') as stream:
    json.dump(dict(exit_code=code,elapsed_seconds=elapsed,source_sha256=source_hash,
        output_sha256=sha(out) if out.exists() else None,log_sha256=sha(log),axiom_rows=axioms,
        canonical_dependencies=fresh_cache,report_dependencies=report_cache,
        canonical_fresh_actual_paths={m:r['output_path'] for m,r in fresh_cache.items()},
        overlay_path=str(OVERLAY),overlay_symlink_hashes={m:r['output_sha256'] for m,r in fresh_cache.items()},
        support_receipt_path=str(SUPPORT),support_receipt_sha256=support_hash,
        support_plan_sha256=sha(SUPPORT_PLAN),canonical_manifest_unchanged=True,
        compiler_sha256=sha(lean),external_trust_boundary=trust,
        trust_boundary='Validated checked old-master Fresh artifacts plus passed dependency-only receipt; pinned external Lean/package artifacts trusted.'),stream,indent=2)
    stream.write('\n')
print(text[-16000:])
print(record)
raise SystemExit(0 if code==0 else 1)
