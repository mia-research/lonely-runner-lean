"""Read-only content/lexical inventory; does not elaborate Lean or compute checkers."""
from pathlib import Path
import json,re,hashlib,sqlite3,collections,datetime
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent;F=R/'LonelyRunnerFresh';G=json.loads((O/'fresh_dependency_graph.json').read_text())
def closure(n):
 seen=set();q=[n]
 while q:
  n=q.pop()
  if n not in seen:seen.add(n);q.extend(G[n])
 return seen
W=closure('Fresh.TailWidthCert');S=closure('Fresh.TailStrip49Cert');assert len(W)==688 and len(S)==686 and S<=W
C=sqlite3.connect('file:'+str(O/'audit.sqlite')+'?mode=ro',uri=True);B={p:h for p,h in C.execute('select path,sha256 from files')};META={p:{'baseline_olean_path':op,'baseline_olean_present':sz is not None,'baseline_source_newer_than_olean':bool(newer),'status_meaning':'census binary metadata only; not current source replay/acceptance'} for p,op,sz,newer in C.execute('select path,olean_path,olean_size,source_newer_than_olean from files')};C.close()
def mask(s):
 # Nested Lean comments and strings masked without changing line/character offsets.
 out=list(s);i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):out[i:i+2]='  ';depth+=1;i+=2
   elif s.startswith('-/',i):out[i:i+2]='  ';depth-=1;i+=2
   else:
    if s[i]!='\n':out[i]=' '
    i+=1
  elif string:
   if s[i]=='\\':
    out[i]=' ';i+=1
    if i<len(s) and s[i]!='\n':out[i]=' '
    i+=1
   elif s[i]=='"':out[i]=' ';string=False;i+=1
   else:
    if s[i]!='\n':out[i]=' '
    i+=1
  elif s.startswith('/-',i):out[i:i+2]='  ';depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);j=len(s) if j<0 else j;out[i:j]=' '*(j-i);i=j
  elif s[i]=='"':out[i]=' ';string=True;i+=1
  else:i+=1
 return ''.join(out),{'unterminated_comment':depth,'unterminated_string':string}
DRE=re.compile(r'(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:{(\[=]+)?')
core={'Fresh.TailStrip49Compute':'exact Nat/Ratio box geometry and Boolean cell/blocker computations','Fresh.TailStrip49CertCode':'compact two-cell decoder, root tuple enumeration and chunk gate','Fresh.TailStrip49Cover':'real-cell, root-cover and blocker/width semantic soundness','Fresh.TailStrip49Cert':'two-cell code soundness, split/root/slice proofs','Fresh.TailWidthCertCode':'compact width decoder, clipping/empty leaves and chunk gate','Fresh.TailWidthCert':'width code soundness, split/root/slice proofs and retained-cell consumer','Fresh.TailCoverComposition':'slow-cell blocker characterization and retained-cell append lemmas','Fresh.BandNoCarve':'BandClearPoint predicate plus conditional band certificate/cascade assembly','Fresh.Framework':'arrangement, isolation, disparity and integer-distance definitions','Fresh.Cascade':'disparity cascade arithmetic, movement and isolation links'}
# Content tags use declared names and executable source tokens; filenames alone never decide a role.
patterns={'cascade_development':r'cascade|Cascade|nextOpening|IsMove|InWay|stabiliz','arrangement_isolation_development':r'Arrangement|Isolation|LonelyRunner|lonelyRunner|isolation','AP_grid_scale_development':r'AP|Grid|grid|scale|Scale|rescal|Step|step','flank_window_cell_development':r'Flank|flank|Window|window|Cell|cell|Band|band|Zone|zone','packet_block_transfer_development':r'Packet|packet|Block|block|Transport|transport|Transfer|transfer|Reversal|reversal','integer_residue_finite_development':r'ZMod|totient|Totient|[Rr]esidue|[Dd]ivisib|[Cc]oprime|valuation|Finset|Fin '}
records=[];gates=[];declarations=[];flags=[];raw_comment_hits=[]
for n in sorted(W):
 p=F/(n.replace('.','/')+'.lean');raw=p.read_bytes();s=raw.decode();code,lex=mask(s);lines=s.splitlines();clines=code.splitlines();ds=list(DRE.finditer(code));decls=[]
 for k,m in enumerate(ds):
  end=ds[k+1].start() if k+1<len(ds) else len(code);chunk=code[m.start():end];sep=chunk.find(':=');sep=sep if sep>=0 else min(len(chunk),2000);statement=s[m.start():m.start()+sep].strip();line=s.count('\n',0,m.start())+1
  dr={'module':n,'kind':m[1],'name':m[2],'line':line,'end_line':s.count('\n',0,end)+1,'statement':statement[:10000],'statement_truncated':len(statement)>10000};decls.append(dr);declarations.append(dr)
 names=' '.join(d['name'] or '' for d in decls);counts=collections.Counter(d['kind'] for d in decls)
 roles=[]
 if n.startswith('Fresh.Nv_'):roles.append({'role':'existing_lower_order_and_framework_port','evidence':'declared PORTED path; separate batch3_nv_port_provenance_v1.json byte comparison'})
 if n in core:roles.append({'role':core[n],'evidence':'actual body/signature review; key declarations indexed'})
 for tag,pat in patterns.items():
  matched=[d for d in decls if re.search(pat,d['name'] or '')]
  if matched:roles.append({'role':tag,'declaration_evidence':[{'name':x['name'],'line':x['line']} for x in matched[:8]],'matching_declarations':len(matched)})
 if counts['theorem']+counts['lemma']:roles.append({'role':'proved_statement_source','declarations':counts['theorem']+counts['lemma'],'correctness_status':'source only; not replayed by this inventory'})
 if any(counts[x] for x in ['def','abbrev','structure','inductive','class']):roles.append({'role':'definition_or_specification_source','declarations':sum(counts[x] for x in ['def','abbrev','structure','inductive','class'])})
 if not roles:roles.append({'role':'import_or_command_module','evidence':code.strip()[:300]})
 imps=re.findall(r'(?m)^\s*import\s+(\S+)',code);local=[x for x in imps if x.startswith('Fresh.')];ext=[x for x in imps if not x.startswith('Fresh.')]
 fl=[];localgates=[]
 for m in re.finditer(r'\b(native_decide|sorry|admit|axiom|unsafe|implemented_by|extern)\b|#(?:eval|reduce)|\b(?:run_meta|run_elab|by_elab)\b|\bdecide\b(?:\s*\+kernel)?',code):
  token=m[0];ln=s.count('\n',0,m.start())+1;owner=next((d for d in reversed(decls) if d['line']<=ln),None);kind='ordinary_decide' if token=='decide' else 'kernel_decide' if token.startswith('decide') else 'execution_or_trust_candidate'
  gr={'module':n,'line':ln,'token':token,'kind':kind,'line_source':lines[ln-1].strip(),'nearest_preceding_declaration':owner['name'] if owner else None,'declaration_attribution':'lexical nearest declaration only; inspect commands outside declarations'};gates.append(gr);localgates.append(gr)
  if kind=='execution_or_trust_candidate':flags.append(gr);fl.append(gr)
 for i,l in enumerate(lines,1):
  if re.search(r'\b(native_decide|sorry|admit|axiom|unsafe)\b',l) and not re.search(r'\b(native_decide|sorry|admit|axiom|unsafe)\b',clines[i-1]):raw_comment_hits.append({'module':n,'line':i,'source':l.strip()[:350],'disposition':'masked comment/string; not an executable trust occurrence'})
 header=re.search(r'/-!.*?-/',s,re.S);rec={'module':n,'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'baseline_sha256':B.get(str(p)),'baseline_match':B.get(str(p))==hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'mtime_ns':p.stat().st_mtime_ns,'in_width_closure':True,'in_strip_closure':n in S,'imports':imps,'local_dependencies':local,'external_dependencies':ext,'baseline_graph_imports_match':sorted(local)==sorted(G[n]),'direct_consumers_in_closure':[x for x in sorted(W) if n in G[x]],'declared_roles':roles,'declaration_counts':dict(counts),'declarations':decls,'lexical_gate_counts':dict(collections.Counter(x['kind'] for x in localgates)),'trust_candidates':fl,'lexical_mask_status':lex,'header_excerpt':header[0][:1800] if header else None,'census_binary_metadata':META.get(str(p)),'printed_axiom_commands':[{'line':i,'source':l.strip()} for i,l in enumerate(lines,1) if re.match(r'^\s*#print\s+axioms\b',clines[i-1])],'standing_owed_comment_markers':[{'line':i,'source':l.strip()} for i,l in enumerate(lines,1) if 'STANDING: OWED' in l],'import_vs_use':'Import edge establishes environment requirement only, not proof-term use; no elaborated theorem-use graph produced'};records.append(rec)
# Hash again to detect read-run drift, separately from baseline drift.
read_drift=[r['path'] for r in records if hashlib.sha256(Path(r['path']).read_bytes()).hexdigest()!=r['sha256']]
summary={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'all closure sources read and indexed; no Lean, checker evaluation or proof-term dependency extraction','width_modules':len(W),'strip_modules':len(S),'width_only':sorted(W-S),'source_bytes':sum(r['bytes'] for r in records),'local_edges':sum(len(r['local_dependencies']) for r in records),'declaration_counts':dict(collections.Counter(d['kind'] for d in declarations)),'gate_counts':dict(collections.Counter(g['kind'] for g in gates)),'execution_or_trust_candidates':flags,'masked_comment_or_string_occurrences':len(raw_comment_hits),'baseline_drift':[r['path'] for r in records if not r['baseline_match']],'read_run_drift':read_drift,'graph_drift':[r['module'] for r in records if not r['baseline_graph_imports_match']],'mask_unclosed':[r['module'] for r in records if any(r['lexical_mask_status'].values())],'baseline_missing_olean':[r['module'] for r in records if not r['census_binary_metadata']['baseline_olean_present']],'baseline_source_newer_than_olean':[r['module'] for r in records if r['census_binary_metadata']['baseline_source_newer_than_olean']], 'printed_axiom_commands':sum(len(r['printed_axiom_commands']) for r in records),'standing_owed_comment_markers':sum(len(r['standing_owed_comment_markers']) for r in records)}
(O/'batch3_checker_core_inventory_v1.json').write_text(json.dumps({'summary':summary,'files':records},indent=2));(O/'batch3_checker_core_gate_index_v1.json').write_text(json.dumps({'summary':summary,'gates':gates,'masked_occurrences':raw_comment_hits},indent=2));print(json.dumps(summary,indent=2))
