from pathlib import Path
import json,re,hashlib,datetime,importlib.util,sqlite3,subprocess,collections
R=Path('/Users/trentpalelei/Desktop/Math Ex');P=R/'reports/n8_exhaustive_audit_2026_12_01';delta=json.loads((P/'batch5_source_snapshot_delta_v1.json').read_text())
sp=importlib.util.spec_from_file_location('inv',P/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
pat=re.compile(r"(?m)^(?:(?:private|noncomputable|protected)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev)\s+([\w.']+)")
db=sqlite3.connect('file:'+str(P/'audit.sqlite')+'?mode=ro',uri=True);base=dict(db.execute('select path,sha256 from files'));baseline_rungs=db.execute("select count(*) from files where surface='fresh' and module like 'Fresh.M4CertRung2_%'").fetchone()[0];db.close()
rows=[];start=datetime.datetime.now(datetime.timezone.utc).isoformat()
for old in delta['observed_additions']:
 p=Path(old['path']);obs=datetime.datetime.now(datetime.timezone.utc).isoformat()
 if not p.exists():rows.append({'path':str(p),'observed_at_utc':obs,'status':'absent_at_read','prior':old});continue
 st=p.stat();b=p.read_bytes();endst=p.stat();text=b.decode();code,errors=inv.mask_lean(text);ms=list(pat.finditer(code));names=[];selected=[];identityprunes=[];body_norm={}
 tupleid=p.stem.removeprefix('M4CertRung2_');terminalprefix='m4rung2_'+tupleid
 for i,m in enumerate(ms):
  name=m.group(1);names.append(name);end=ms[i+1].start() if i+1<len(ms) else len(code);clean=code[m.start():end];cut=clean.find(':=');span=text[m.start():end]
  wanted=name in [terminalprefix+'_rootAdm',terminalprefix+'_cert',terminalprefix+'_boxClear','hforestClosed','hforestEnum','hforestPruneDomZone','hn17_'+tupleid] or name.startswith(terminalprefix+'_pruneDom_')
  if wanted:
   statement=span[:cut].strip() if cut>=0 else span.strip();body=clean[cut+2:].strip() if cut>=0 else ''
   # Remove trailing print commands/namespace ends, not proof content.
   proof=body.split('#print')[0].strip();proof=re.split(r'(?m)^end\b',proof)[0].strip()
   record={'name':name,'line':text.count('\n',0,m.start())+1,'statement':statement,'source_body_excerpt':span,'body_masked_sha256':hashlib.sha256(proof.encode()).hexdigest(),'hpruneZone_arguments':re.findall(r'\(hpruneZone_(\d+)\s*:',statement)}
   if name.startswith(terminalprefix+'_pruneDom_'):record['identity_proof']=proof=='h';identityprunes.append(record)
   if name in [terminalprefix+'_cert',terminalprefix+'_boxClear']:
    normalized=proof.replace('m4resData_'+tupleid,'BANKED_DATA').replace('m4res_'+tupleid,'BOX_RECORD').replace('hn17_'+tupleid,'HN17')
    normalized=re.sub(r'(hforestPruneDomZone)(?:\s+hpruneZone_\d+)+',r'\1 PRUNE_ARGUMENTS',normalized);normalized=' '.join(normalized.split());body_norm[name.removeprefix(terminalprefix+'_')]=normalized
   selected.append(record)
 sha=hashlib.sha256(b).hexdigest();node_defs=[n for n in names if re.fullmatch(r'node\d+',n)];tree_defs=[n for n in names if re.fullmatch(r'tree\d+',n)]
 rows.append({'path':str(p),'module':'Fresh.'+p.stem,'namespace':'Fresh.'+p.stem,'tuple':[int(x) for x in tupleid.split('_')],'observed_at_utc':obs,'source_sha256':sha,'prior_delta_sha256':old['sha256'],'same_as_batch5_delta':sha==old['sha256'],'bytes':len(b),'lines':text.count('\n')+1,'mtime_ns_before':st.st_mtime_ns,'mtime_ns_after':endst.st_mtime_ns,'changed_during_read':(st.st_mtime_ns,st.st_size)!=(endst.st_mtime_ns,endst.st_size),'in_frozen_census':str(p) in base,'imports':re.findall(r'(?m)^import\s+([^\n]+)',code),'namespace_variable_include_context':[{'line':n,'source':s} for n,s in enumerate(text.splitlines(),1) if re.match(r'^(namespace |open |variable |include |section )',s)],'header_excerpt':'\n'.join(text.splitlines()[:32]),'lexical_errors':errors,'lexical_risk_flags':[{'token':m.group(),'line':code.count('\n',0,m.start())+1} for m in inv.RISK.finditer(code)],'declaration_count':len(names),'node_definition_count':len(node_defs),'tree_definition_count':len(tree_defs),'prune_identity_count':len(identityprunes),'all_prune_wrappers_identity':all(x['identity_proof'] for x in identityprunes),'verdictNoCompl_declaration_count':sum(n.startswith('verdictNoCompl') for n in names),'reachutcProj_declaration_count':sum(n.startswith('reachutcProj') for n in names),'ReachUtcVerdict_code_occurrences':len(re.findall(r'\bReachUtcVerdict\b',code)),'no_zone_chain_of_reach_utc_code_occurrences':len(re.findall(r'\bno_zone_chain_of_reach_utc\b',code)),'expStates_definition_count':sum(n.startswith('expStates_') for n in names),'hiPos_declaration_count':sum(n.startswith('hiPos_') for n in names),'normalized_terminal_bodies':body_norm,'selected_declarations':selected})
mods=[r['module'] for r in rows if 'module' in r];query=r'^import\s+(?:'+'|'.join(re.escape(m) for m in mods)+r')\s*$';sr=subprocess.run(['rg','-n',query,'LonelyRunnerFresh/Fresh','--glob','*.lean'],cwd=R,text=True,capture_output=True);assert sr.returncode in[0,1]
helper_targets={'M4CertSound':['DfsRootAdm','DfsSoftAdm','m4CertSound_of_data','m4boxClear_of_data'],'ReachUtcProof':['ReachUtcVerdict','no_zone_chain_of_reach_utc','DfsPruneDomZone','zone_of_dfsSoftAdm_realized','m4CertSound_of_forest_zone','unrestricted_false','no_zone_chain_leaf2'],'MechDataBatch':['M4CertSound','m4boxClear_of_cert'],'UClosureKill':['ChainlessClear'],'M4ZoneFinal':['m4BoxNoCarvePinned_proved'],'BandAssembly6':['lonelyRunnerEight_of_band_tail6']}
helpers=[]
for name,wanted in helper_targets.items():
 p=R/'LonelyRunnerFresh/Fresh'/(name+'.lean');b=p.read_bytes();t=b.decode();code,err=inv.mask_lean(t);ms=list(pat.finditer(code));ds=[]
 for i,m in enumerate(ms):
  if m.group(1) not in wanted:continue
  end=ms[i+1].start() if i+1<len(ms) else len(code);span=t[m.start():end];clean=code[m.start():end];cut=clean.find(':=');ds.append({'name':m.group(1),'line':t.count('\n',0,m.start())+1,'statement':span[:cut].strip() if cut>=0 else span.strip(),'source_body_excerpt':span})
 sha=hashlib.sha256(b).hexdigest();helpers.append({'path':str(p),'sha256':sha,'matches_frozen_census':base.get(str(p))==sha,'declarations':ds})
report={'rules':[13,17,18,20,22],'scope':'Six exact additions in batch5 delta; read-only current-source admission evidence, not frozen census mutation or compiler acceptance.','observed_start_utc':start,'observed_end_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'frozen_source_baseline_count':23249,'baseline_Fresh_Rung2_count':baseline_rungs,'baseline_delta_file_sha256':hashlib.sha256((P/'batch5_source_snapshot_delta_v1.json').read_bytes()).hexdigest(),'additions':rows,'external_current_import_search':{'scope':'current Fresh .lean source import lines','query':query,'stdout':sr.stdout,'exit_code':sr.returncode,'boundary':'Static source import evidence, not environment-resolved theorem dependencies or all historical consumers.'},'helper_statement_body_evidence':helpers,'verification':'No compiler, generator, active source edit, SQLite writer or census/replay admission. Lexical flags are not axiom closure.'}
(P/'batch7_m4_delta_source_evidence_v1.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
for r in rows:
 print(Path(r['path']).name,'stable',r.get('same_as_batch5_delta'),'nodes',r.get('node_definition_count'),'prunes',r.get('prune_identity_count'),'cert args',[len(x['hpruneZone_arguments']) for x in r.get('selected_declarations',[]) if x['name'].endswith('_cert')],'risks',r.get('lexical_risk_flags'))
print('Direct imports',sr.stdout or'none');print('Generic helper drift',[x['path'] for x in helpers if not x['matches_frozen_census']])
