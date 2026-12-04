"""Exact replay of one unchanged historical counterexample, never candidate discovery."""
from pathlib import Path
from fractions import Fraction as F
import contextlib,hashlib,importlib.util,io,json,datetime
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[1]
path_source=ROOT/'LonelyRunner/experiments/nN/redo/cascade_path_map_v1.py'
cover_source=ROOT/'experiments/n8/frontier_seam_cover_v1.py'
proof_source=ROOT/'LonelyRunnerFresh/Fresh/FrontierCarveCapFalse.lean'
inputs={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [path_source,cover_source,proof_source]}
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(module)
    return module
path_module=load('_audit_fixed_frontier_path',path_source)
cover_module=load('_audit_fixed_frontier_cover',cover_source)
rhos=list(map(F,['1','2767/1000','749/200','957/200','123/20','683/100','11889/500']))
assert rhos[1:]==cover_module.rs and min(rhos)==1
steps,R=path_module.path(rhos)
trace=[]
for s in steps:
    old,new=s['R'],s['R2'];blockers=[]
    for i,r in enumerate(rhos):
        lap=int((r*old+1)//8)
        if abs(r*old-8*lap)<1:blockers.append({'rank':i+1,'lap':lap,'exit':F(8*lap+1)/r})
    assert blockers and new==max(x['exit'] for x in blockers) and new>old
    setter=s['setter'];lap=s['lap'];r=rhos[setter]
    assert F(8*lap-1)<r*old<F(8*lap+1) and r*new==8*lap+1
    assert sorted(s['blockers'])==sorted(x['rank']-1 for x in blockers)
    trace.append({'R':str(old),'forced_next':str(new),'setter_rank':setter+1,'setter_lap':lap,'blocked':[{k:str(v) if isinstance(v,F) else v for k,v in x.items()} for x in blockers]})
offsets=[r*R-8*((r*R+4)//8) for r in rhos]
assert R==F(6500,683) and len(steps)==24 and all(abs(x)>=1 for x in offsets)
chain=cover_module.chain
assert len(chain)==21 and chain[0][0]<1<chain[0][1] and chain[-1][1]>7
assert all(b0>a1 and b1>b0 for (_,b0,_,_),(a1,b1,_,_) in zip(chain,chain[1:]))
left,right=F(73)/rhos[-1],F(31)/rhos[-2]
assert right>left
report={'status':'checked_exact_stored_case_only','recorded_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'input_sha256':inputs,'input_changed_after_run':[str(p) for p in [path_source,cover_source,proof_source] if hashlib.sha256(p.read_bytes()).hexdigest()!=inputs[str(p)]],'readings':list(map(str,rhos)),'positive_distinct_physical_realization':['1']+[str(1+r) for r in rhos],'moves':len(steps),'landing_R':str(R),'nearest_lap_offsets':list(map(str,offsets)),'all_clear':True,'trace':trace,'strict_overlap_cover_chain':[{'lower':str(a),'upper':str(b),'rank':rank,'lap':lap} for a,b,rank,lap in chain],'cover_chain_length':len(chain),'failed_classifier_inequality':{'31_over_rho6':str(right),'73_over_rho7':str(left),'difference':str(right-left),'claimed_leq_is_false':True},'mechanism':{'distinguishing_feature':'Middle-reading zones bridge the proposed last-two-reading seam; the demanded seam inequality fails despite a strict21-zone carve of[1,7].','forcing':'Each saved max-exit setter remains blocked throughout its interval to the next exit; after24 forced moves every exact offset is clear. The minimum reading blocks(0,1), so this trace also excludes earlier positive normalized isolation.','same_or_different':'Same latest-opening displacement mechanism; the refuted object is the coarse frontier classifier, not isolation.'},'scope':'One existing unchanged rational case. Exact arithmetic validation, not new population search, current Lean refutation replay or integration.'}
assert not report['input_changed_after_run']
(OUT/'batch4_frontier_stored_case_replay_v1.json').write_text(json.dumps(report,indent=2))
print(json.dumps({k:v for k,v in report.items() if k not in ['trace','strict_overlap_cover_chain']},indent=2))
