from pathlib import Path
import subprocess,json,re,hashlib,importlib.util,datetime,sqlite3
R=Path('/Users/trentpalelei/Desktop/Math Ex');P=R/'reports/n8_exhaustive_audit_2026_12_01'
scopes=['LonelyRunnerFresh/Fresh','docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh','reports/n8_exhaustive_audit_2026_12_01/historical_route_candidates_v1','reports/n8_retrospective_2026_12_01/recovered_branch']
tokens=['retained_residual','TailResidual','SurvivingGlobalTail','ExactFourType','NearKernelType','secondDifference_kernel_clear','additive_kernel_clear','StrictSixPrefix','StrictFifthCappedPrefix','fast_append_of_open_window','large_prefix_of_failure','twoFast_cap47','four_slow_above47','fifth_cap108','comparable_top_of_failure','ClearAnyTime','positive_clear_or_exact_four_kernel']
pattern='|'.join(tokens)
r=subprocess.run(['rg','-l',pattern,*scopes,'--glob','*.lean'],cwd=R,text=True,capture_output=True,check=True);candidates=r.stdout.splitlines()
extra=['docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/FiniteKernels.lean','LonelyRunnerFresh/Fresh/TailSlowWidthKernel.lean','LonelyRunnerFresh/Fresh/TailStrip49Kernel.lean','LonelyRunnerFresh/Fresh/TailCellSeparation.lean']
sp=importlib.util.spec_from_file_location('inv',P/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
db=sqlite3.connect('file:'+str(P/'audit.sqlite')+'?mode=ro',uri=True);base=dict(db.execute('select path,sha256 from files'));db.close()
replay=json.loads((P/'batch5_initial_replay_snapshot_v1.json').read_text());hist=json.loads((P/'target_routes_findings_manifest_v1.json').read_text())['historical_candidates'];histby={r['saved_source']:r for r in hist}
pat=re.compile(r"(?m)^(?:(?:private|noncomputable|protected)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev)\s+([\w.']+)")
sources=[]
for rel in sorted(set(candidates+extra)):
 p=R/rel;t=p.read_text();code,err=inv.mask_lean(t);ds=list(pat.finditer(code));blocks=[]
 for i,m in enumerate(ds):
  end=ds[i+1].start() if i+1<len(ds) else len(code);clean=code[m.start():end];matches=sorted(set(re.findall(pattern,clean)))
  if not matches and rel not in extra and m.group(1) not in ['strict_prefix_or_short_relation','four_fast_window','arithmeticPlane_cascade_fixed','additivePlane_cascade_fixed','clear_scaledArithmeticPlane','clear_scaledAdditivePlane','classical_eight_of_bounded_nonplane_profiles','secondDifferenceRows','additiveRows']:continue
  if p.stem=='FiniteKernels' and m.group(1)!='four_rows_positive_kernel':continue
  span=t[m.start():end];cut=clean.find(':=')
  blocks.append({'name':m.group(1),'line':t.count('\n',0,m.start())+1,'matched_tokens':matches,'statement':span[:cut].strip() if cut>=0 else span.strip(),'source_body_excerpt':span})
 sha=hashlib.sha256(p.read_bytes()).hexdigest();module='Fresh.'+p.stem if rel.startswith('LonelyRunnerFresh/Fresh/') else None;h=histby.get(str(p))
 sources.append({'path':str(p),'sha256':sha,'matches_current_census':sha==base[str(p)] if str(p) in base else None,'raw_search_candidate':rel in candidates,'classification':'declaration code candidate' if blocks else 'only comments/import-context matched; no declaration-body match','lexical_errors':err,'namespace_open_variable_context':[{'line':n,'source':s} for n,s in enumerate(t.splitlines(),1) if re.match(r'^(namespace |open |variable |include |section )',s)],'declarations':blocks,'historical_provenance':h,'replay_at_batch5_start':replay['modules'].get(module,{}).get('status','not_recorded') if module else 'not_recorded_on_current_Fresh_surface'})
scount={scope:len(list((R/scope).rglob('*.lean'))) for scope in scopes}
report={'rules':[13,17,18,20,22],'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'Bounded identifier search with rg, then comment/literal-masked declaration/body extraction. All resulting targeted relevant bodies inspected; lexical matches are not environment-resolved dependencies. No new mathematical experiment/build.','scopes':scount,'tokens':tokens,'raw_candidate_count':len(candidates),'additional_current_helper_sources':extra,'sources':sources,'replay_snapshot_sha256':hashlib.sha256((P/'batch5_initial_replay_snapshot_v1.json').read_bytes()).hexdigest(),'trust_boundary':replay['trust_boundary']}
(P/'batch5_tail_source_candidates_evidence_v1.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print('Scope sizes',scount,'raw candidates',len(candidates),'sources',len(sources),'extracted declarations',sum(len(s['declarations']) for s in sources));print('Drift',[s['path'] for s in sources if s['matches_current_census'] is False]);print('Comment-only',[s['path'] for s in sources if not s['declarations']])
