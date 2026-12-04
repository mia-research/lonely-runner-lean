#!/usr/bin/env python3
"""One reviewed 98-module Fresh dependency replay; reuse 14 verified partial passes."""
import argparse, hashlib, json, os, subprocess, time
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
AUDIT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
SOURCE_ROOT=ROOT/'LonelyRunnerFresh'
MANIFEST=AUDIT/'fresh_isolated_replay_v3.json'
TRUST=AUDIT/'external_trust_boundary_v1.json'
OLD_BUILD=AUDIT/'isolated_build'
V2=ROOT/'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/NATIVE_ORDER_DEPENDENCY_CHECK_v2'
V3=ROOT/'reports/n8_exhaustive_audit_2026_12_01/lead_coordination_2026_12_04/NATIVE_ORDER_DEPENDENCY_CHECK_v3'
PLAN=HERE/'dependency_plan_v1.json'
OUTPUT=HERE/'isolated_build'; LOGS=HERE/'isolated_logs'; METADATA=HERE/'module_metadata_v3'
RECEIPT=HERE/'NEWdependency_replay_v5.json'
V2_MODULES=(
 'Fresh.Nv_SteppingN','Fresh.Nv_ManyDirectionsN','Fresh.Nv_RealRowsN',
 'Fresh.Nv_ExactMergeN','Fresh.Nv_RealTransferN','Fresh.Nv_RealFiveN',
 'Fresh.Nv_MergeFiveN','Fresh.Nv_MergeSixN','Fresh.Nv_OrderSixSecFiveN')
V3_MODULES=(
 'Fresh.Nv_OrderSixPropElevenEN','Fresh.Nv_OrderSixSecFiveEN',
 'Fresh.Nv_OrderSixEightNativeN','Fresh.Nv_OrderSixSixNativeN','Fresh.Nv_OrderSixSixRestN')
REUSE=set(V2_MODULES)|set(V3_MODULES)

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
    with src.open('rb') as a,dst.open('xb') as b:
        while True:
            block=a.read(1024*1024)
            if not block: break
            b.write(block)
    assert sha(src)==sha(dst)

def module_evidence(root,m):
    md=root/'module_metadata_v3'/(m.replace('.','_')+'.json')
    log=root/'isolated_logs'/(m.replace('.','_')+'.log')
    out=outpath(root/'isolated_build',m)
    assert md.is_file() and log.is_file() and out.is_file(), f'{m}: missing prior pass artifact'
    meta=json.loads(md.read_text())
    src=srcpath(m); direct={x for x in imports(src) if x.startswith('Fresh.')}
    expected_kind='native_order_dependency_module_v2' if root==V2 or (root==V3 and m in V2_MODULES) else 'native_order_dependency_module_v3'
    assert meta.get('kind')==expected_kind, f'{m}: unexpected prior evidence kind {meta.get("kind")}'
    assert meta.get('status')=='passed' and meta.get('exit_code')==0 and meta.get('module')==m
    assert meta.get('source_path')==str(src) and meta.get('source_sha256')==sha(src)
    assert meta.get('output_path')==str(out) and meta.get('output_sha256')==sha(out)
    assert meta.get('log_path')==str(log) and meta.get('log_sha256')==sha(log)
    deps=meta.get('dependency_output_hashes',{})
    assert set(deps)==direct, f'{m}: prior direct import keyset mismatch'
    return {'root':root,'meta_path':md,'log_path':log,'out_path':out,'meta':meta,'deps':deps}

ap=argparse.ArgumentParser()
ap.add_argument('command',choices=['build-dependencies'])
ap.add_argument('--reviewed-plan-sha',required=True)
args=ap.parse_args()
assert sha(PLAN)==args.reviewed_plan_sha
plan=json.loads(PLAN.read_text())
assert plan['fresh_module_count']==98 and plan['reuse_count']==76 and plan['new_compile_count']==22
assert set(plan['topological_fresh_modules'])=={r['module'] for r in plan['module_records']}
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
assert len(REUSE)==14 and REUSE<=set(rows)
assert all(rows[m]['disposition']=='compile_to_new_output' for m in REUSE)
assert not OUTPUT.exists() and not LOGS.exists() and not METADATA.exists() and not RECEIPT.exists()
# Pin both failed prior attempts without treating them as support.
failed_attempts=[]
for root,module in ((V2,'Fresh.Nv_OrderSixPropElevenEN'),(V3,'Fresh.Nv_OrderSixSecFiveNativeK2N')):
    md=root/'module_metadata_v3'/(module.replace('.','_')+'.json')
    log=root/'isolated_logs'/(module.replace('.','_')+'.log')
    out=outpath(root/'isolated_build',module)
    x=json.loads(md.read_text())
    assert x.get('status')=='failed' and x.get('exit_code')=='timeout'
    assert x.get('module')==module and x.get('source_sha256')==sha(srcpath(module))
    assert x.get('log_path')==str(log) and sha(log)==x.get('log_sha256')
    assert x.get('output_path')==str(out) and not out.exists()
    failed_attempts.append({'module':module,'metadata_path':str(md),'metadata_sha256':sha(md),
        'log_path':str(log),'log_sha256':sha(log),'output_path':str(out),'output_absent':True})
OUTPUT.mkdir(); LOGS.mkdir(); METADATA.mkdir()
source_before=dict(plan['source_hashes_before'])
expected_outputs={}; canonical={}; staged_old={}
# Stage all accepted old-master Fresh outputs in the overlay prefix.
for r in plan['module_records']:
    m=r['module']; s=srcpath(m); assert sha(s)==r['source_sha256']==source_before[m]
    direct={x for x in imports(s) if x.startswith('Fresh.')}
    assert direct==set(r['direct_fresh_imports'])
    if r['disposition']!='reuse_checked_old_output': continue
    old=Path(r['old_output_path']); out=outpath(OUTPUT,m); rec=state['modules'][m]
    assert rec['status']=='checked' and rec['source_sha256']==sha(s)
    assert old==OLD_BUILD/(m.replace('.','/')+'.olean') and sha(old)==r['output_sha256']==rec['output_sha256']
    deps=rec.get('dependency_output_hashes',{})
    assert set(deps)==direct
    for d in direct: assert expected_outputs[d]==deps[d], f'{m}: old-master edge hash mismatch {d}'
    out.parent.mkdir(parents=True,exist_ok=True)
    assert not out.exists() and not out.is_symlink()
    out.symlink_to(old)
    assert out.is_symlink() and out.resolve()==old.resolve() and sha(out)==r['output_sha256']
    expected_outputs[m]=r['output_sha256']
    canonical[m]={'module':m,'source_path':str(s),'source_sha256':sha(s),
        'output_path':str(old),'output_sha256':r['output_sha256'],'dependency_output_hashes':deps,
        'reuse_basis':'checked old-master source/output/direct-dependency hashes'}
    staged_old[m]={'module':m,'original_path':str(old),'staged_path':str(out),'output_sha256':r['output_sha256']}

new_records={}; reused={}; original_evidence={}
for m in plan['topological_fresh_modules']:
    if m not in REUSE: continue
    root=V2 if m in V2_MODULES else V3
    ev=module_evidence(root,m); direct=set(rows[m]['direct_fresh_imports'])
    assert set(ev['deps'])==direct
    for d,h in ev['deps'].items(): assert expected_outputs[d]==h, f'{m}: saved prior edge output mismatch {d}'
    s=srcpath(m); out=outpath(OUTPUT,m); log=LOGS/(m.replace('.','_')+'.log'); md=METADATA/(m.replace('.','_')+'.json')
    out.parent.mkdir(parents=True,exist_ok=True)
    assert not out.exists() and not out.is_symlink()
    out.symlink_to(ev['out_path'])
    assert out.is_symlink() and out.resolve()==ev['out_path'].resolve() and sha(out)==sha(ev['out_path'])
    copy_exclusive(ev['log_path'],log); copy_exclusive(ev['meta_path'],md)
    expected_outputs[m]=sha(out)
    rec={'kind':'native_order_dependency_module_v3','status':'passed','module':m,
        'source_path':str(s),'source_sha256':sha(s),'output_path':str(out),'output_sha256':sha(out),
        'dependency_output_hashes':dict(ev['deps']),'log_path':str(log),'log_sha256':sha(log),
        'metadata_path':str(md),'metadata_sha256':sha(md),'exit_code':0,
        'reused_original_output_path':str(ev['out_path']),'reused_original_log_path':str(ev['log_path']),
        'reused_original_metadata_path':str(ev['meta_path']),
        'reused_original_metadata_sha256':sha(ev['meta_path']),
        'evidence_copy_is_byte_identical':True,'elapsed_seconds':ev['meta'].get('elapsed_seconds'),
        'timeout_seconds_original':ev['meta'].get('timeout_seconds')}
    new_records[m]=rec; reused[m]=rec
    original_evidence[m]={'run_dir':str(root),'metadata_path':str(ev['meta_path']),
        'metadata_sha256':sha(ev['meta_path']),'log_path':str(ev['log_path']),'log_sha256':sha(ev['log_path']),
        'output_path':str(ev['out_path']),'output_sha256':sha(ev['out_path'])}
    print(f'PASS reused {m} {rec["output_sha256"]}',flush=True)

# Compile only the eight modules without validated prior passes, in reviewed topological order.
env=os.environ.copy(); env['LEAN_PATH']=':'.join([str(OUTPUT),*state['external_paths']])
for r in plan['module_records']:
    m=r['module']; s=srcpath(m); direct=r['direct_fresh_imports']
    deps={d:expected_outputs[d] for d in direct}
    if r['disposition']=='reuse_checked_old_output' or m in reused: continue
    out=outpath(OUTPUT,m); out.parent.mkdir(parents=True,exist_ok=True)
    log=LOGS/(m.replace('.','_')+'.log'); md=METADATA/(m.replace('.','_')+'.json')
    if out.exists() or log.exists() or md.exists(): raise FileExistsError(m)
    print(f'START {m} (no subprocess wall timeout)',flush=True)
    start=time.monotonic()
    with log.open('x') as stream:
        code=subprocess.run([str(lean),str(s),'-o',str(out)],cwd=SOURCE_ROOT,env=env,
            stdout=stream,stderr=subprocess.STDOUT).returncode
    elapsed=time.monotonic()-start
    assert sha(s)==r['source_sha256']
    rec={'kind':'native_order_dependency_module_v3','status':'passed' if code==0 and out.is_file() else 'failed',
        'module':m,'source_path':str(s),'source_sha256':sha(s),'output_path':str(out),
        'output_sha256':sha(out) if out.is_file() else None,'dependency_output_hashes':deps,
        'log_path':str(log),'log_sha256':sha(log),'exit_code':code,'elapsed_seconds':elapsed,
        'wall_timeout':'none','metadata_path':str(md)}
    with md.open('x') as f: json.dump(rec,f,indent=2); f.write('\n')
    if rec['status']!='passed': raise RuntimeError(f'first Lean failure {m}: {code}; log {log}')
    expected_outputs[m]=rec['output_sha256']; new_records[m]=rec
    print(f'PASS {m} {rec["output_sha256"]}',flush=True)

# Final integrity checks. Failed attempts and all reused evidence remain byte-stable.
for m,h in source_before.items(): assert sha(srcpath(m))==h, f'source changed: {m}'
for m,h in canonical.items():
    old=OLD_BUILD/(m.replace('.','/')+'.olean'); staged=outpath(OUTPUT,m)
    assert sha(old)==h['output_sha256'] and staged.is_symlink() and sha(staged)==h['output_sha256']
for m,ev in original_evidence.items():
    for key in ('metadata','log','output'): assert sha(ev[key+'_path'])==ev[key+'_sha256']
    rec=new_records[m]; staged=outpath(OUTPUT,m)
    assert staged.is_symlink() and staged.resolve()==Path(ev['output_path']).resolve()
    assert sha(staged)==rec['output_sha256']
    assert sha(rec['metadata_path'])==rec['metadata_sha256'] and sha(rec['log_path'])==rec['log_sha256']
for rec in new_records.values():
    assert sha(srcpath(rec['module']))==rec['source_sha256']
    assert sha(rec['output_path'])==rec['output_sha256']
    for d,h in rec['dependency_output_hashes'].items(): assert expected_outputs[d]==h
for ev in failed_attempts:
    assert sha(ev['metadata_path'])==ev['metadata_sha256'] and sha(ev['log_path'])==ev['log_sha256']
    assert not Path(ev['output_path']).exists()
assert sha(MANIFEST)==manifest_hash and sha(TRUST)==trust_hash
assert sha(ROOT/'LonelyRunner/lake-manifest.json')==trust['lake_manifest_sha256']
for pkg in trust['package_pins']['packages']:
    rev=subprocess.check_output(['git','-C',str(ROOT/'LonelyRunner/.lake/packages'/pkg['name']),
        'rev-parse','HEAD'],text=True).strip(); assert rev==pkg['rev']
receipt={'kind':'native_order_dependency_replay_v4','status':'passed','scope':'DEPENDENCIES_ONLY',
    'target_compiled':False,'target_output':None,'plan_path':str(PLAN),'plan_sha256':sha(PLAN),
    'canonical_dependencies':canonical,'staged_reused_outputs':staged_old,
    'reused_partial_successes':reused,'new_dependencies':new_records,
    'reused_partial_count':len(reused),'reused_partial_original_evidence':original_evidence,
    'partial_v3_success_original_evidence':{m:{'output_path':ev['output_path'],'output_sha256':ev['output_sha256'],
      'log_path':ev['log_path'],'log_sha256':ev['log_sha256'],'metadata_path':ev['metadata_path'],
      'metadata_sha256':ev['metadata_sha256']} for m,ev in original_evidence.items()},
    'prior_failure_attempts':failed_attempts,'manifest_sha256_before_after':manifest_hash,
    'trust_record_sha256_before_after':trust_hash,'canonical_manifest_unchanged':True,
    'all_source_hashes_before_after':source_before,
    'external_trust_boundary':{'record':str(TRUST),'lean_binary_sha256':trust['lean_binary_sha256'],
      'lake_manifest_sha256':trust['lake_manifest_sha256'],
      'package_revisions':{p['name']:p['rev'] for p in trust['package_pins']['packages']},
      'external_paths':state['external_paths'],'boundary_note':trust.get('boundary')},'trust_record_path':str(TRUST)}
assert len(reused)==14 and len(canonical)==76 and len(new_records)==22
with RECEIPT.open('x') as f: json.dump(receipt,f,indent=2); f.write('\n')
print(RECEIPT)
