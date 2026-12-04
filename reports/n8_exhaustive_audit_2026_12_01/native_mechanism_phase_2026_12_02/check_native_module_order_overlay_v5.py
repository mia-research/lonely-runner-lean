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
SUPPORT_DIR=ROOT/'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/NATIVE_ORDER_DEPENDENCY_CHECK_v4'
SUPPORT=SUPPORT_DIR/'NEWdependency_replay_v5.json'
SUPPORT_PLAN=SUPPORT_DIR/'dependency_plan_v1.json'
OLD_MANIFEST=AUDIT/'fresh_isolated_replay_v3.json'
TRUST_PATH=AUDIT/'external_trust_boundary_v1.json'
OVERLAY=HERE/(args.module+'.import_overlay_v2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

assert SUPPORT.is_file(), f'approved dependency receipt is not present: {SUPPORT}'
support_hash=sha(SUPPORT)
assert support_hash==args.support_sha, 'dependency receipt SHA mismatch'
support=json.loads(SUPPORT.read_text())
assert support.get('status')=='passed' and support.get('scope')=='DEPENDENCIES_ONLY'
assert support.get('target_compiled') is False
assert sha(SUPPORT_PLAN)==support.get('plan_sha256')
assert support.get('plan_sha256')=='a37a8c69e01b41967f3a5e22ca2b9be5408a5f65aabf4f5f74543d5946435082'
assert support.get('canonical_manifest_unchanged') is True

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
partial_rows=support['reused_partial_successes']
assert len(canonical_rows)==76 and len(new_rows)==22 and len(canonical_rows)+len(new_rows)==98
assert set(canonical_rows).isdisjoint(new_rows)
assert set(canonical_rows)|set(new_rows)==set(plan_rows)
support_rows={**canonical_rows,**new_rows}
assert set(staged_rows)==set(canonical_rows)
assert len(partial_rows)==14 and support.get('reused_partial_count')==14 and set(partial_rows)<=set(new_rows)
partial_originals=support['partial_v3_success_original_evidence']
assert set(partial_originals)==set(partial_rows)
assert plan.get('target_sha256')==plan.get('target_expected_sha256')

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

def merge_validated(dst,src,context):
    for module,record in src.items():
        if module in dst:
            assert dst[module].get('source_sha256')==record.get('source_sha256'), f'{context}: source conflict {module}'
            assert dst[module].get('output_sha256')==record.get('output_sha256'), f'{context}: output conflict {module}'
            if 'record_sha256' in record:
                assert dst[module].get('record_sha256')==record.get('record_sha256'), f'{context}: receipt conflict {module}'
        else:
            dst[module]=record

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
        elif not is_external(m):
            raise RuntimeError(f'unverified external namespace imported by {module}: {m}')

    child_closure={}
    for dep in direct_fresh:
        child_closure.update(fresh_cache[dep]['closure'])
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
            if module in partial_rows:
                partial=partial_rows[module]
                assert partial==row and row.get('evidence_copy_is_byte_identical') is True
                assert row.get('metadata_path')==str(meta) and row.get('metadata_sha256')==sha(meta)
                assert row.get('log_path')==str(log) and row.get('log_sha256')==sha(log)
                assert partial.get('reused_original_output_path')
                assert partial.get('reused_original_log_path')
                original_out=Path(partial['reused_original_output_path'])
                original_log=Path(partial['reused_original_log_path'])
                original_meta=Path(partial['reused_original_metadata_path'])
                original_evidence=partial_originals[module]
                assert original_evidence['output_path']==str(original_out)
                assert original_evidence['log_path']==str(original_log)
                assert original_evidence['metadata_path']==str(original_meta)
                assert original_evidence['output_sha256']==partial['output_sha256']
                assert original_evidence['log_sha256']==partial['log_sha256']
                assert original_evidence['metadata_sha256']==partial['reused_original_metadata_sha256']
                assert out.is_symlink() and out.resolve()==original_out.resolve()
                assert sha(original_out)==row['output_sha256']
                assert sha(original_log)==row['log_sha256']
                assert sha(original_meta)==partial['reused_original_metadata_sha256']
                assert sha(meta)==row['metadata_sha256']==sha(original_meta)
                assert mr.get('output_path')==str(original_out)
                assert mr.get('log_path')==str(original_log)
            else:
                assert not out.is_symlink(), f'{module}: compiled output unexpectedly symlinked'
                assert mr.get('output_path')==str(out)
                assert mr.get('log_path')==str(log)
            meta_hash=sha(meta)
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

    closure=dict(child_closure)
    closure[module]={'module':module,'source_sha256':source_hash,
        'output_sha256':actual_out_hash,'output_path':str(actual_out_path)}
    result={'module':module,'source_path':str(src),'source_sha256':source_hash,
            'output_path':str(actual_out_path),'output_sha256':actual_out_hash,
            'dependency_output_hashes':{d:fresh_cache[d]['output_sha256'] for d in sorted(direct_fresh)},
            'closure':closure}
    if row is not None and module not in canonical_rows:
        result.update({'metadata_path':str(meta),'metadata_sha256':meta_hash,
            'log_path':str(log),'log_sha256':row['log_sha256']})
        if module in partial_rows:
            result['original_output_path']=row['reused_original_output_path']
            result['original_log_path']=row['reused_original_log_path']
            result['original_metadata_path']=row['reused_original_metadata_path']
    fresh_cache[module]=result
    visiting.remove(module)
    return result

def is_external(module):
    return any(module==p or module.startswith(p+'.') for p in ('Mathlib','Lean','Init','Std'))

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
    else:
        lp=None
    imports=direct_imports(src)
    fresh_edges={}; report_edges={}
    for dep in imports:
        if dep.startswith('Fresh.'):
            item=validate_fresh(dep)
            fresh_edges.update(item['closure'])
        elif is_external(dep):
            continue
        else:
            item=validate_report(dep)
            merge_validated(fresh_edges,item['canonical_dependencies'],f'{module} Fresh closure')
            merge_validated(report_edges,item['closure'],f'{module} report closure')
    saved_fresh=rec.get('canonical_dependencies')
    saved_report=rec.get('report_dependencies')
    if module=='H1HullClearanceV4' and saved_fresh is None and saved_report is None:
        # This one legacy receipt stores the Fresh closure as dependency_evidence.
        # Accept only if its current source has no report imports and it exactly binds
        # the recursively validated current Fresh closure by source and output hashes.
        legacy=rec.get('dependency_evidence')
        assert isinstance(legacy,dict), f'{module}: missing legacy dependency evidence'
        assert not report_edges, f'{module}: legacy adapter cannot cover report imports'
        assert set(legacy)==set(fresh_edges), f'{module}: legacy Fresh closure differs from current imports'
        for dep,actual in fresh_edges.items():
            assert legacy[dep].get('source_sha256')==actual['source_sha256']
            assert legacy[dep].get('output_sha256')==actual['output_sha256']
        saved_fresh=legacy
        saved_report={}
    assert isinstance(saved_fresh,dict) and isinstance(saved_report,dict), (
        f'{module}: prior receipt lacks saved dependency closure hashes; refusing stale olean')
    assert set(saved_fresh)==set(fresh_edges), f'{module}: saved Fresh dependency closure differs from current imports'
    assert set(saved_report)==set(report_edges), f'{module}: saved report dependency closure differs from current imports'
    for dep,actual in fresh_edges.items():
        saved=saved_fresh[dep]
        assert saved.get('source_sha256')==actual['source_sha256']
        assert saved.get('output_sha256')==actual['output_sha256']
    for dep,actual in report_edges.items():
        saved=saved_report[dep]
        assert saved.get('source_sha256')==actual['source_sha256']
        assert saved.get('output_sha256')==actual['output_sha256']
        assert saved.get('record_sha256')==actual['record_sha256']
        if 'record_path' in saved:
            assert Path(saved['record_path']).resolve()==Path(actual['record_path']).resolve()
        else:
            # Legacy parent receipts omit path; exact module selection plus receipt hash pins the selected record.
            assert saved.get('record_sha256')==actual['record_sha256']
    closure=dict(report_edges)
    closure[module]={'source_sha256':sha(src),'output_sha256':sha(out),
        'record_path':str(receipt_path),'record_sha256':sha(receipt_path)}
    result={'source_sha256':sha(src),'output_sha256':sha(out),
            'record_path':str(receipt_path),'record_sha256':sha(receipt_path),
            'direct_imports':imports,'closure':closure,
            'canonical_dependencies':fresh_edges,'report_dependencies':report_edges,
            'log_path':str(lp) if lp else None,'log_sha256':rec.get('log_sha256')}
    report_cache[module]=result; visiting.remove(module)
    return result

# Validate the entire reviewed 98-module support closure, not just whatever
# a potentially updated report source happens to import.
for module in plan['topological_fresh_modules']:
    validate_fresh(module)

src=HERE/(args.module+'.lean')
assert src.is_file(), f'missing report source {src}'
target_fresh={}; target_report={}
for dep in direct_imports(src):
    if dep.startswith('Fresh.'):
        target_fresh.update(validate_fresh(dep)['closure'])
    elif is_external(dep):
        continue
    else:
        item=validate_report(dep)
        merge_validated(target_fresh,item['canonical_dependencies'],'target Fresh closure')
        merge_validated(target_report,item['closure'],'target report closure')

source_hash=sha(src)
log=HERE/(args.module+'.check_v4.log')
out=HERE/(args.module+'.olean')
record=HERE/(args.module+'.check_v4.json')
assert not log.exists() and not out.exists() and not record.exists(), 'refusing to overwrite report outputs'
assert not OVERLAY.exists(), f'refusing to overwrite overlay directory: {OVERLAY}'
report_fresh_root=HERE/'Fresh'
if report_fresh_root.exists():
    stale=list(report_fresh_root.rglob('*.olean'))
    assert not stale, f'Fresh OLean shadow exists in report directory: {stale[0]}'
overlay_fresh={m:r for m,r in target_fresh.items()}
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
assert sha(lean)==trust['lean_binary_sha256']
for m,r in fresh_cache.items():
    assert sha(Path(r['source_path']))==r['source_sha256']
    assert sha(Path(r['output_path']))==r['output_sha256']
    if r.get('log_path'):
        assert sha(Path(r['log_path']))==r['log_sha256']
        assert sha(Path(r['metadata_path']))==r['metadata_sha256']
    if m in canonical_rows:
        staged=Path(staged_rows[m]['staged_path'])
        assert staged.is_symlink() and staged.resolve()==Path(r['output_path']).resolve()
    if m in partial_rows:
        for key in ('original_output_path','original_log_path','original_metadata_path'):
            p=Path(r[key]); assert p.is_file()
        assert sha(Path(r['original_output_path']))==r['output_sha256']
        assert sha(Path(r['original_log_path']))==partial_rows[m]['log_sha256']
        assert sha(Path(r['original_metadata_path']))==partial_rows[m]['reused_original_metadata_sha256']
    if m in target_fresh:
        staged=output_path(OVERLAY,m)
        assert staged.is_symlink() and staged.resolve()==Path(r['output_path']).resolve() and sha(staged)==r['output_sha256']
for m,r in report_cache.items():
    assert sha(HERE/(m+'.lean'))==r['source_sha256'] and sha(HERE/(m+'.olean'))==r['output_sha256']
    assert sha(Path(r['record_path']))==r['record_sha256']
    if r.get('log_path'): assert sha(Path(r['log_path']))==r['log_sha256']
text=log.read_text(errors='replace')
axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
for pkg in trust['package_pins']['packages']:
    assert subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip()==pkg['rev']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
with record.open('x') as stream:
    json.dump(dict(exit_code=code,elapsed_seconds=elapsed,source_sha256=source_hash,
        output_sha256=sha(out) if out.exists() else None,log_sha256=sha(log),axiom_rows=axioms,
        canonical_dependencies=target_fresh,report_dependencies=target_report,
        canonical_fresh_actual_paths={m:r['output_path'] for m,r in target_fresh.items()},
        overlay_path=str(OVERLAY),overlay_symlink_hashes={m:r['output_sha256'] for m,r in target_fresh.items()},
        support_receipt_path=str(SUPPORT),support_receipt_sha256=support_hash,
        support_plan_sha256=sha(SUPPORT_PLAN),support_plan_target_sha256=plan['target_sha256'],
        target_source_sha256=source_hash,canonical_manifest_unchanged=True,
        compiler_sha256=sha(lean),external_trust_boundary=trust,
        trust_boundary='Validated checked old-master Fresh artifacts plus passed dependency-only receipt; pinned external Lean/package artifacts trusted.'),stream,indent=2)
    stream.write('\n')
print(text[-16000:])
print(record)
raise SystemExit(0 if code==0 else 1)
