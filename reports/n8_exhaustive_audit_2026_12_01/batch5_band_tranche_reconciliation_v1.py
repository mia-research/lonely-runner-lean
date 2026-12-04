"""Bounded source/data bookkeeping for existing band consumers; no mathematical checker/search/build."""
from pathlib import Path
import re,json,hashlib,sqlite3,collections,datetime
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent;F=R/'LonelyRunnerFresh/Fresh';X=R/'experiments/n8'
C=sqlite3.connect('file:'+str(O/'audit.sqlite')+'?mode=ro',uri=True);B=dict(C.execute('select path,sha256 from files'));W=collections.defaultdict(list)
for scope,item,kind,status,evidence in C.execute('select * from workitems'):
 if scope=='fresh':W[item].append(dict(check_kind=kind,status=status,evidence=evidence))
C.close();A={x['path']:x for x in map(json.loads,(O/'artifact_manifest.jsonl').read_text().splitlines())}
sel={
'BandComp':['bandRange_max_in_bands','bandTuple_orderStructure','bandSideWindowV_pins0','bandSideWindowV_perm_fix0','bandCertData6S_of_tranches','bandCertData6_of_tranches','lonelyRunnerEight_of_trancheSlots','bandFixedR0_perm','bandWindowType_perm','bandW1_perm','bandSeamPlane_perm','bandCertData5T_perm','bandSideWindowV_g_of_sortedCover','bandPinch_g_of_sortedCover'],
'BandCompBoxes':[], 'BandNoCarve':['clearPoint_of_bandCert','bandTuple','outsideBelow17_of_bandData'],
'BandAssembly6':['filterAssembly_of_bandData6','lonelyRunnerEight_of_band_tail6'],
'BandCertDataExt':['noCarve_of_sideWindowV','clearPoint_of_sideWindowV','clearPoint_of_bandCert6','outsideBelow17_of_bandData6','leaves3739_discharged'],
'SortPerm7':['exists_perm_sorted','hSort_discharged'],
'Band1723Tranche':['tranche_instance','h1723_discharge','h1723_discharged'],
'BandWindow1723Grand':['bandWindow1723_tranche'],
'BandWindow1723Data':['bandWindow_of_int'],
'X24Tranche':['splitCover_discharge','rowCover_discharge','hX24_discharge','hX24_discharged'],
'X24Grand':['x24_tranche_cover'], 'X24RowCore':['x24row_cert'], 'X24ParamsCore':['x24cert_of_params'],
'BandWin2529Grand':['bandWin2529_tranche','bandWin2529_slot'],
'BandWin2529RGrand':['bandWin2529R_tranche'],
'BandWin2941Grand':['bandWin2941_tranche'],
'BandWin2941Tranche':['tranche_instance','h2941_discharge','h2941_discharged'],
'BandWin4149Grand':['bandWin4149_tranche'],
'BandRepOffGrand':['offplane_tranche_swv','bandCertData6_offplane_slice'],
'BandReplayPinchFull':['bandPinch_tranche_discharged'],
'BandReplayBulkCore':['bandBulk_of_rowOK','bandBulk_of_mem'],
'BandReplayBulkCompressed':['bandBulk_25_29_rows','bandBulk_25_29'],
'BandReplayBulkT1':['bandBulkT1'], 'BandWin4143Grand':[], 'Band2529Tranche':[], 'BandWin4149Tranche':[]}
source={};candidates=[]
def evidence(p):
 if str(p) in source:return source[str(p)]
 digest=hashlib.sha256();size=0
 with p.open('rb') as fin:
  for block in iter(lambda:fin.read(1048576),b''):digest.update(block);size+=len(block)
 h=digest.hexdigest();bs=B.get(str(p),A.get(str(p),{}).get('sha256'));ev={'path':str(p),'bytes':size,'sha256':h,'baseline_sha256':bs,'baseline_match':h==bs,'mtime_ns':p.stat().st_mtime_ns};source[str(p)]=ev;return ev
for mod,ns in sel.items():
 p=F/(mod+'.lean')
 if not p.exists():candidates.append({'module':'Fresh.'+mod,'status':'candidate path absent from current bounded source tree'});continue
 s=p.read_text();ev=evidence(p);ds=list(re.finditer(r'(?m)^(?:private )?(?:noncomputable )?(?:theorem|def|structure) (\w+)',s))
 found=set()
 for i,m in enumerate(ds):
  name=m[1]
  if name not in ns:continue
  found.add(name);end=ds[i+1].start() if i+1<len(ds) else len(s);chunk=s[m.start():end];sep=chunk.find(':=');statement=chunk[:sep].strip();body=chunk[sep+2:] if sep>=0 else '';ids=sorted(set(map(int,re.findall(r'\bwF0_(\d+)\b',statement))))
  candidates.append({'module':'Fresh.'+mod,'name':name,'line':s.count('\n',0,m.start())+1,'source':ev,'statement':statement,'statement_sha256':hashlib.sha256(statement.encode()).hexdigest(),'body_sha256':hashlib.sha256(body.encode()).hexdigest(),'membership_face_ids_in_signature':{'count':len(ids),'min':min(ids) if ids else None,'max':max(ids) if ids else None},'direct_imports':re.findall(r'(?m)^import (\S+)',s),'root_workitems_snapshot':W['Fresh.'+mod],'grade':'source consumer inspected; no new Lean acceptance or universal membership proof claimed'})
 for n in set(ns)-found:candidates.append({'module':'Fresh.'+mod,'name':n,'status':'name not found by bounded explicit declaration index; not global absence'})
# Read all generated direct family chunk sources, hash and count actual per-piece declarations.
families={}
for fam,pat in [('1723',r'BandWindow1723_\d+'),('2941',r'BandWin2941_\d+_\d+'),('4149',r'BandWin4149_\d+_\d+'),('X24T',r'X24Params_T\d+'),('X24S',r'X24Split_S\d+'),('offplane',r'BandRepOff_\d+')]:
 rows=[];ids=[]
 for p in sorted(F.glob('*.lean')):
  if not re.fullmatch(pat,p.stem):continue
  s=p.read_text();ev=evidence(p);ids+=list(map(int,re.findall(r'(?m)^noncomputable def wF0_(\d+)\b',s)));rows.append({'module':'Fresh.'+p.stem,'source':ev,'imports':re.findall(r'(?m)^import (\S+)',s),'piece_lower_face_defs':len(re.findall(r'(?m)^noncomputable def wF0_\d+\b',s)),'literal_decide_kernel_occurrences':len(re.findall(r'\bdecide\s*\+kernel\b',s)),'status':'source identity and declaration bookkeeping; no gate evaluation'})
 families[fam]={'sources':len(rows),'files':rows,'piece_face_ids_count':len(ids),'unique_face_ids':len(set(ids)),'contiguous_face_ids_from0':sorted(ids)==list(range(len(ids))) if ids else None}
# Existing per-range manifests: no recertification; source JSONL line counts only.
mans=[]
for p in sorted(X.glob('bandwin*manifest*.json')):
 if not any(x in p.name for x in ['2941','4149']):continue
 j=json.loads(p.read_text());ev=evidence(p);items=j if isinstance(j,list) else [j];sm=[]
 for m in items:
  r={k:m[k] for k in ['range','infile','leaves','certified_leaves','failed_leaves','failed_why','pieces','distinct_signatures']};jp=X/('bandwin'+('2941' if '2941' in p.name else '4149')+'_'+m['range']+'_v1.jsonl');r['jsonl_records']=sum(1 for l in jp.read_text().splitlines() if l.strip()) if jp.exists() else None
  if jp.exists():evidence(jp)
  r['manifest_failed_entries']=m.get('failed',[]);sm.append(r)
 mans.append({'manifest':ev,'records':sm})
# Exact syntactic wrapper membership comparison, after whitespace removal only.
def binder(s,thm):
 st=s.index('theorem '+thm);a=s.index('(h :',st)+len('(h :');level=1
 for b in range(a,len(s)):
  if s[b]=='(':level+=1
  elif s[b]==')':
   level-=1
   if level==0:return s[a:b]
 raise AssertionError(thm)
def body(s,name):return re.search(r'def '+re.escape(name)+r'[^\n]*:=\s*(.*?)\n\n',s,re.S)[1]
checks=[]
for wrap,cover,grand,thm in [('Band1723Tranche','Band1723Cover','BandWindow1723Grand','bandWindow1723_tranche'),('BandWin2941Tranche','Band2941Cover','BandWin2941Grand','bandWin2941_tranche'),('X24Tranche','X24RowCover','X24Grand','x24_tranche_cover')]:
 a=body((F/(wrap+'.lean')).read_text(),cover);b=binder((F/(grand+'.lean')).read_text(),thm);norm=lambda x:re.sub(r'\s+','',x);checks.append({'wrapper':wrap,'cover':cover,'grand':grand,'theorem':thm,'whitespace_normalized_membership_expression_equal':norm(a)==norm(b),'wrapper_expression_sha256':hashlib.sha256(norm(a).encode()).hexdigest(),'grand_expression_sha256':hashlib.sha256(norm(b).encode()).hexdigest()})
for fn in ['bandwindow_1723_results.tsv','build_bandwin2941_v1.tsv','bandwin2941_compile_run.log','bandwin4143_census_v1.py','bandwin4143_emit_v1.py','bandwin4143_41_43_census_v1.json','bandwin4143_41_43_d1_v1.jsonl','bandwin4143_41_43_refined_roots.txt','bandwin4143_41_43_refined_v1.jsonl','bandwin4143_41_43_failed_v1.jsonl','bandwin4143_census_v1.log','bandwindow_1723_gen_v1.py','bandwindow_1723_compile_v1.py','bandwin2941_gen_v1.py','bandwin2941_compile_v1.py','bandwin4149_gen_v1.py','bandwin4149_compile_v1.py','bandrep_offplane_gen_v1.py','bandwin_2529_split_v1.py','bandwin_2529_emit_v1.py','bandwin_2529_resister_emit_v1.py']:
 evidence(X/fn)
for rel in ['docs/n8/transfer_2026_11_11_v2/lean_kernel/Fresh/X24Theorem.lean','docs/n8/RUNNING_LOG_order8_v1.md','experiments/n8/obligation_audit_2026_11_11/BandCertSemantics.lean']:evidence(R/rel)
# Source-only reason the existing seven-dimensional measure check is degenerate.
measure_source=(X/'bandwindow_1723_gen_v1.py').read_text();measure_note={'source':'experiments/n8/bandwindow_1723_gen_v1.py','pin_width_definition':'W_DELTA0 = 0','measure_line':264,'verify_cover_line':271,'derivation':'leaf_state sets delta0=0; children_of resets delta0=0; measure multiplies delta[i]/D for all7coordinates, hence every relevant volume is0. Equality of sums does not independently establish coverage. Correct full child enumeration and retained subtree construction are separate evidence.','status':'source derivation only; no generated coverage audit rerun'}
c4143=json.loads((X/'bandwin4143_41_43_census_v1.json').read_text());c4143['stored_d1_records']=sum(1 for l in (X/'bandwin4143_41_43_d1_v1.jsonl').open() if l.strip());c4143['stored_refined_records']=sum(1 for l in (X/'bandwin4143_41_43_refined_v1.jsonl').open() if l.strip());c4143['stored_failure_records']=sum(1 for l in (X/'bandwin4143_41_43_failed_v1.jsonl').open() if l.strip());c4143['status']='PassA record complete in saved census; passB current dump partial and no completion fields; no generation rerun'
G=json.loads((O/'fresh_dependency_graph.json').read_text());importers={n:[x for x,ds in G.items() if 'Fresh.'+n in ds] for n in ['Band1723Tranche','X24Tranche','BandWin2529Grand','BandWin2529RGrand','BandWin2941Tranche','BandWin4149Grand','SortPerm7']}
procedural_findings={'4143_emitter':[{'line':20,'feature':'FRESH derives from experiments directory, so resolves outside active workspace proof project','status':'source-derived path mismatch; not executed'},{'line':71,'feature':'emit_batch unpacks (pi,q) from each part item; main passes dictionaries and downstream expects dict records','status':'source-derived data-shape mismatch; not executed'}],'2941_caps':{'recorded_failures':234,'domain':'35_37_window, D64, slow face448or449, top2339through2349','procedural_cause':'decomp returns None under denominator/depth/piece limits; no mathematical impossibility follows','geometric_certificate_match':'not understood; no complete per-leaf mapping to existing alternate certificates established by bounded sources'},'prior2529_evidence':['certificate_findings.md','window2529_reconciliation_v1.md'],'literal_discharge_scope':'all current named wrapper discharges retain hcovering or explicit membership','schema_expressivity':'reuse BandCertSemantics singleton-equivalence; not finite-bank coverage or implemented integration'}
read_run_drift=[]
for ev in source.values():
 d=hashlib.sha256()
 with Path(ev['path']).open('rb') as inp:
  for block in iter(lambda:inp.read(1048576),b''):d.update(block)
 ev['post_read_sha256']=d.hexdigest();ev['changed_during_audit']=ev['post_read_sha256']!=ev['sha256']
 if ev['changed_during_audit']:read_run_drift.append(ev['path'])
result={'direct_importers_snapshot':importers,'procedural_findings':procedural_findings,'read_run_drift':read_run_drift,'existing4143_pipeline':c4143,'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'bounded current candidate consumers and direct generated family sources; reuse prior2529geometric diagnostic; no arrangement/checker runs','candidate_declarations':candidates,'direct_families':families,'manifest_records':mans,'wrapper_membership_checks':checks,'degenerate_measure_audit':measure_note,'evidence_files':list(source.values()),'baseline_drift':[x['path'] for x in source.values() if not x['baseline_match']]}
(O/'batch5_band_tranche_reconciliation_v1.json').write_text(json.dumps(result,indent=2));(O/'batch5_band_candidate_evidence_ledger_v1.json').write_text(json.dumps({'observed_utc':result['observed_utc'],'candidates':candidates,'evidence_files':list(source.values())},indent=2));print(json.dumps({'candidates':len(candidates),'family_counts':{f:{k:v for k,v in d.items() if k!='files'} for f,d in families.items()},'wrapper_membership_checks':checks,'drift':result['baseline_drift']},indent=2))
