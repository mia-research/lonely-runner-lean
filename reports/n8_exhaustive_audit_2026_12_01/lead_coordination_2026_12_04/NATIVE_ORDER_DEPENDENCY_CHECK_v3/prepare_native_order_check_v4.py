#!/usr/bin/env python3
"""Retry the one reviewed Fresh dependency closure, reusing verified partial passes."""
import argparse, hashlib, json, os, shutil, subprocess, time
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
AUDIT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
SOURCE_ROOT=ROOT/'LonelyRunnerFresh'
MANIFEST=AUDIT/'fresh_isolated_replay_v3.json'
TRUST=AUDIT/'external_trust_boundary_v1.json'
OLD_BUILD=AUDIT/'isolated_build'
PARTIAL=ROOT/'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/NATIVE_ORDER_DEPENDENCY_CHECK_v2'
PARTIAL_BUILD=PARTIAL/'isolated_build'
PARTIAL_LOGS=PARTIAL/'isolated_logs'
PARTIAL_META=PARTIAL/'module_metadata_v3'
PARTIAL_FINAL=PARTIAL/'BUILD_FINAL_v1.json'
PLAN=HERE/'dependency_plan_v1.json'
OUTPUT=HERE/'isolated_build'
LOGS=HERE/'isolated_logs'
METADATA=HERE/'module_metadata_v3'
RECEIPT=HERE/'NEWdependency_replay_v4.json'
TIMEOUT=1200
REUSE=(
 'Fresh.Nv_SteppingN','Fresh.Nv_ManyDirectionsN','Fresh.Nv_RealRowsN',
 'Fresh.Nv_ExactMergeN','Fresh.Nv_RealTransferN','Fresh.Nv_RealFiveN',
 'Fresh.Nv_MergeFiveN','Fresh.Nv_MergeSixN','Fresh.Nv_OrderSixSecFiveN')

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def srcpath(m): return SOURCE_ROOT/(m.replace('.','/')+'.lean')
def outpath(root,m): return root/(m.replace('.','/')+'.olean')
def imports(p):
    return [m for line in Path(p).read_text().splitlines() if line.startswith('import ')
            for m in line[7:].split()]
def copy_exclusive(src,dst):
    src,dst=Path(src),Path(dst)
    if not src.is_file() or dst.exists(): raise FileExistsError(f'{src} -> {dst}')
    dst.parent.mkdir(parents=True,exist_ok=True)
    with src.open('rb') as a,dst.open('xb') as b: shutil.copyfileobj(a,b)
    assert sha(src)==sha(dst)

ap=argparse.ArgumentParser()
ap.add_argument('command',choices=['build-dependencies'])
ap.add_argument('--reviewed-plan-sha',required=True)
args=ap.parse_args()
assert sha(PLAN)==args.reviewed_plan_sha
plan=json.loads(PLAN.read_text())
assert plan['fresh_module_count']==98 and plan['reuse_count']==76 and plan['new_compile_count']==22
state=json.loads(MANIFEST.read_text()); manifest_hash=sha(MANIFEST)
trust=json.loads(TRUST.read_text()); trust_hash=sha(TRUST)
lean=Path(trust['lean_binary'])
assert sha(lean)==trust['lean_binary_sha256']
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    rev=subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip()
    assert rev==pkg['rev']

rows={r['module']:r for r in plan['module_records']}
assert set(REUSE)<=set(rows)
assert all(rows[m]['disposition']=='compile_to_new_output' for m in REUSE)
assert not OUTPUT.exists() and not LOGS.exists() and not METADATA.exists() and not RECEIPT.exists()
partial_final=json.loads(PARTIAL_FINAL.read_text())
assert partial_final.get('exit_code')==1 and partial_final.get('dependency_receipt_exists') is False
partial_final_hash=sha(PARTIAL_FINAL)
OUTPUT.mkdir(); LOGS.mkdir(); METADATA.mkdir()
source_before=dict(plan['source_hashes_before'])
expected_outputs={}
canonical={}; staged_old={}

# Stage all 76 accepted old outputs into the new Fresh import prefix.
for r in plan['module_records']:
    m=r['module']; s=srcpath(m); assert sha(s)==r['source_sha256']
    fresh={x for x in imports(s) if x.startswith('Fresh.')}
    assert fresh==set(r['direct_fresh_imports'])
    if r['disposition']!='reuse_checked_old_output': continue
    old=Path(r['old_output_path']); out=outpath(OUTPUT,m)
    rec=state['modules'][m]
    assert rec['status']=='checked' and rec['source_sha256']==sha(s)
    assert old==OLD_BUILD/(m.replace('.','/')+'.olean') and sha(old)==r['output_sha256']==rec['output_sha256']
    assert set(rec.get('dependency_output_hashes',{}))==fresh
    for d in fresh: assert expected_outputs[d]==rec['dependency_output_hashes'][d]
    out.parent.mkdir(parents=True,exist_ok=True)
    if out.exists() or out.is_symlink(): raise FileExistsError(out)
    out.symlink_to(old)
    assert out.is_symlink() and out.resolve()==old.resolve() and sha(out)==r['output_sha256']
    expected_outputs[m]=r['output_sha256']
    canonical[m]={'module':m,'source_path':str(s),'source_sha256':sha(s),
        'output_path':str(old),'output_sha256':r['output_sha256'],
        'dependency_output_hashes':dict(rec.get('dependency_output_hashes',{})),
        'reuse_basis':'v3 checked old-master source/output/direct-dependency hashes'}
    staged_old[m]={'module':m,'original_path':str(old),'staged_path':str(out),
        'output_sha256':r['output_sha256']}

# Bind the retry to the recorded 180-second timeout (empty compiler log, no output).
timeout_module='Fresh.Nv_OrderSixPropElevenEN'
timeout_row=rows[timeout_module]
timeout_meta_path=PARTIAL_META/(timeout_module.replace('.','_')+'.json')
timeout_log_path=PARTIAL_LOGS/(timeout_module.replace('.','_')+'.log')
timeout_meta=json.loads(timeout_meta_path.read_text())
timeout_out=outpath(PARTIAL_BUILD,timeout_module)
assert timeout_meta.get('status')=='failed' and timeout_meta.get('exit_code')=='timeout'
assert timeout_meta.get('timeout_seconds')==180 and timeout_meta.get('elapsed_seconds',0)>=180
assert timeout_meta.get('source_sha256')==sha(srcpath(timeout_module))==timeout_row['source_sha256']
assert timeout_meta.get('output_path')==str(timeout_out) and not timeout_out.exists()
assert timeout_meta.get('log_path')==str(timeout_log_path)
timeout_direct={x for x in imports(srcpath(timeout_module)) if x.startswith('Fresh.')}
assert set(timeout_meta.get('dependency_output_hashes',{}))==timeout_direct
for d,h in timeout_meta['dependency_output_hashes'].items(): assert expected_outputs[d]==h
assert sha(timeout_log_path)==timeout_meta.get('log_sha256')
timeout_failure_before={'metadata_path':str(timeout_meta_path),'metadata_sha256':sha(timeout_meta_path),
    'log_path':str(timeout_log_path),'log_sha256':sha(timeout_log_path),
    'output_path':str(timeout_out),'output_absent':True}

new_records={}; reused_partial={}
partial_before={}

def validate_old_partial(m):
    r=rows[m]; s=srcpath(m)
    oldout=outpath(PARTIAL_BUILD,m)
    oldlog=PARTIAL_LOGS/(m.replace('.','_')+'.log')
    oldmeta=PARTIAL_META/(m.replace('.','_')+'.json')
    assert oldout.is_file() and oldlog.is_file() and oldmeta.is_file()
    meta=json.loads(oldmeta.read_text())
    direct={x for x in imports(s) if x.startswith('Fresh.')}
    assert meta['status']=='passed' and meta['exit_code']==0 and meta['module']==m
    assert meta['source_path']==str(s) and meta['source_sha256']==sha(s)==r['source_sha256']
    assert meta['output_path']==str(oldout) and meta['output_sha256']==sha(oldout)
    assert meta['log_path']==str(oldlog) and meta['log_sha256']==sha(oldlog)
    deps=meta.get('dependency_output_hashes',{})
    assert set(deps)==direct
    for d in direct: assert expected_outputs[d]==deps[d]
    return oldout,oldlog,oldmeta,meta,deps

# Copy nine successful partial artifacts byte-for-byte; don't edit their records.
for m in REUSE:
    oldout,oldlog,oldmeta,meta,deps=validate_old_partial(m)
    staged=outpath(OUTPUT,m)
    staged.parent.mkdir(parents=True,exist_ok=True)
    if staged.exists() or staged.is_symlink(): raise FileExistsError(staged)
    staged.symlink_to(oldout)
    assert staged.is_symlink() and staged.resolve()==oldout.resolve() and sha(staged)==sha(oldout)
    log=LOGS/(m.replace('.','_')+'.log'); md=METADATA/(m.replace('.','_')+'.json')
    copy_exclusive(oldlog,log); copy_exclusive(oldmeta,md)
    expected_outputs[m]=sha(staged)
    partial_before[m]={'output_path':str(oldout),'output_sha256':sha(oldout),
        'log_path':str(oldlog),'log_sha256':sha(oldlog),
        'metadata_path':str(oldmeta),'metadata_sha256':sha(oldmeta)}
    rec={'kind':'native_order_dependency_module_v3','status':'passed','module':m,
        'source_path':str(srcpath(m)),'source_sha256':sha(srcpath(m)),
        'output_path':str(staged),'output_sha256':sha(staged),
        'dependency_output_hashes':dict(deps),'log_path':str(log),'log_sha256':sha(log),
        'metadata_path':str(md),'metadata_sha256':sha(md),'exit_code':0,
        'elapsed_seconds':meta['elapsed_seconds'],'timeout_seconds_original':meta['timeout_seconds'],
        'reused_original_output_path':str(oldout),'reused_original_log_path':str(oldlog),
        'reused_original_metadata_path':str(oldmeta),'reused_original_metadata_sha256':sha(oldmeta),
        'evidence_copy_is_byte_identical':True}
    new_records[m]=rec; reused_partial[m]=rec
    print(f'PASS reused-partial {m} {rec["output_sha256"]}',flush=True)

env=os.environ.copy(); env['LEAN_PATH']=':'.join([str(OUTPUT),*state['external_paths']])
old_hashes={m:r['output_sha256'] for m,r in canonical.items()}
for r in plan['module_records']:
    m=r['module']; s=srcpath(m); direct=r['direct_fresh_imports']
    deps={d:expected_outputs[d] for d in direct}
    if r['disposition']=='reuse_checked_old_output': continue
    if m in reused_partial:
        assert deps==reused_partial[m]['dependency_output_hashes']
        continue
    out=outpath(OUTPUT,m); out.parent.mkdir(parents=True,exist_ok=True)
    log=LOGS/(m.replace('.','_')+'.log'); md=METADATA/(m.replace('.','_')+'.json')
    if out.exists() or log.exists() or md.exists(): raise FileExistsError(m)
    print(f'START {m} timeout={TIMEOUT}s',flush=True)
    start=time.monotonic()
    with log.open('x') as stream:
        try:
            code=subprocess.run([str(lean),str(s),'-o',str(out)],cwd=SOURCE_ROOT,env=env,
                stdout=stream,stderr=subprocess.STDOUT,timeout=TIMEOUT).returncode
        except subprocess.TimeoutExpired: code='timeout'
    elapsed=time.monotonic()-start
    assert sha(s)==r['source_sha256']
    rec={'kind':'native_order_dependency_module_v3','status':'passed' if code==0 and out.is_file() else 'failed',
        'module':m,'source_path':str(s),'source_sha256':sha(s),
        'output_path':str(out),'output_sha256':sha(out) if out.is_file() else None,
        'dependency_output_hashes':deps,'log_path':str(log),'log_sha256':sha(log),
        'exit_code':code,'elapsed_seconds':elapsed,'timeout_seconds':TIMEOUT}
    with md.open('x') as f: json.dump(rec,f,indent=2); f.write('\n')
    if rec['status']!='passed': raise RuntimeError(f'first failure {m}: {code}; log {log}')
    expected_outputs[m]=rec['output_sha256']; new_records[m]=rec
    print(f'PASS {m} {rec["output_sha256"]}',flush=True)

# Final source, accepted old artifacts, staged links, partial evidence and trust checks.
for m,h in source_before.items(): assert sha(srcpath(m))==h, f'source changed: {m}'
for m,h in old_hashes.items():
    assert sha(OLD_BUILD/(m.replace('.','/')+'.olean'))==h
    staged=outpath(OUTPUT,m); assert staged.is_symlink() and sha(staged)==h
for m,ev in partial_before.items():
    for kind in ('output','log','metadata'): assert sha(ev[kind+'_path'])==ev[kind+'_sha256']
    rec=new_records[m]
    staged=outpath(OUTPUT,m)
    assert staged.is_symlink() and staged.resolve()==Path(ev['output_path']).resolve()
    assert sha(staged)==ev['output_sha256']
    assert sha(rec['log_path'])==rec['log_sha256'] and sha(rec['metadata_path'])==rec['metadata_sha256']
assert sha(PARTIAL_FINAL)==partial_final_hash
assert sha(timeout_meta_path)==timeout_failure_before['metadata_sha256']
assert sha(timeout_log_path)==timeout_failure_before['log_sha256'] and not timeout_out.exists()
for m,rec in new_records.items():
    assert sha(srcpath(m))==rec['source_sha256'] and sha(rec['output_path'])==rec['output_sha256']
    for d,h in rec['dependency_output_hashes'].items(): assert expected_outputs[d]==h
assert sha(MANIFEST)==manifest_hash and sha(TRUST)==trust_hash
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    rev=subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip(); assert rev==pkg['rev']

receipt={'kind':'native_order_dependency_replay_v3','status':'passed','scope':'DEPENDENCIES_ONLY',
    'target_compiled':False,'target_output':None,'plan_path':str(PLAN),'plan_sha256':sha(PLAN),
    'canonical_dependencies':canonical,'staged_reused_outputs':staged_old,
    'reused_partial_successes':reused_partial,'new_dependencies':new_records,
    'partial_v3_dependency_receipt_exists':False,
    'partial_v3_final_status_path':str(PARTIAL_FINAL),
    'partial_v3_final_status_sha256':partial_final_hash,
    'partial_v3_success_original_evidence':partial_before,
    'partial_v3_timeout_failure_evidence':timeout_failure_before,
    'manifest_sha256_before_after':manifest_hash,'trust_record_sha256_before_after':trust_hash,
    'canonical_manifest_unchanged':True,'all_source_hashes_before_after':source_before,
    'external_trust_boundary':{'record':str(TRUST),'lean_binary_sha256':trust['lean_binary_sha256'],
      'lake_manifest_sha256':trust['lake_manifest_sha256'],
      'package_revisions':{p['name']:p['rev'] for p in trust['package_pins']['packages']},
      'external_paths':state['external_paths'],'boundary_note':trust.get('boundary')},
    'trust_record_path':str(TRUST)}
with RECEIPT.open('x') as f: json.dump(receipt,f,indent=2); f.write('\n')
print(RECEIPT)
