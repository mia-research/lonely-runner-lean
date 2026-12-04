"""Export direct declaration dependencies and selected signatures from isolated outputs."""
from pathlib import Path
import hashlib,json,os,subprocess,time,sys
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
state=json.loads((OUT/'fresh_isolated_replay_v3.json').read_text())
rows={m:v for m,v in state['modules'].items() if v['status']=='checked'}
assert not any(v['status']=='running' for v in state['modules'].values()), 'Do not overlap audit compilers'
build=OUT/'isolated_build'
inputs=[]
for m,v in rows.items():
    op=build/(m.replace('.','/')+'.olean')
    src=ROOT/'LonelyRunnerFresh'/(m.replace('.','/')+'.lean')
    assert hashlib.sha256(op.read_bytes()).hexdigest()==v['output_sha256'],m
    assert hashlib.sha256(src.read_bytes()).hexdigest()==v['source_sha256'],m
    inputs.append({'module':m,'source_sha256':v['source_sha256'],'output_sha256':v['output_sha256']})
template=(OUT/'batch2_declaration_export_template_v1.txt').read_text()
body=template.replace('IMPORTS','\n'.join('import '+m for m in sorted(rows)))
body=body.replace('liftTermElabM <| PrettyPrinter.ppExpr info.type','liftTermElabM do PrettyPrinter.ppExpr info.type')
body=body.replace('#[`Fresh.LandingCert.landing_cert,','#[`Fresh.LandingRule.landing_rule, `Fresh.LandingRule.landing_isLeast, `Fresh.LandingCert.landing_cert,')
src=OUT/'batch2_declaration_export_v1.lean'
assert not src.exists(), 'Preserve existing source/attempt; use a new version for corrections'
src.write_text(body)
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.29.1/bin/lean'
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(build)]+state['external_paths'])
cmd=[str(lean),src.name];t=time.monotonic();log=OUT/'batch2_declaration_export_v1.log'
try:
    with log.open('w') as stream:
        r=subprocess.run(cmd,cwd=OUT,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
    rc=r.returncode;status='checked' if rc==0 else 'failed'
except subprocess.TimeoutExpired:
    rc=None;status='timeout'
decls=[];targets=[];misses=[]
for line in log.read_text().splitlines():
    for tag,bag in [('AUDIT_DECL ',decls),('AUDIT_TARGET ',targets)]:
        if line.startswith(tag):
            try:bag.append(json.loads(line[len(tag):]))
            except json.JSONDecodeError:misses.append(line[:500])
with (OUT/'batch2_declaration_direct_dependencies_v1.jsonl').open('w') as stream:
    for d in decls:stream.write(json.dumps(d)+'\n')
(OUT/'batch2_declaration_selected_types_v1.json').write_text(json.dumps(targets,indent=2))
summary={'status':status,'exit_code':rc,'seconds':round(time.monotonic()-t,3),'command':cmd,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'controlled_inputs':inputs,'local_declarations':len(decls),'selected_signatures':len(targets),'json_parse_errors':misses,'boundary':'Direct constants are declaration edges, not all mathematical assumptions; selected ordinary premises appear in printed types. External package build artifacts remain trusted.'}
(OUT/'batch2_declaration_export_manifest_v1.json').write_text(json.dumps(summary,indent=2))
print(json.dumps({k:v for k,v in summary.items() if k!='controlled_inputs'},indent=2))
sys.exit(0 if status=='checked' and not misses and len(targets)==9 else 2)
