from pathlib import Path
import json,re,hashlib,importlib.util
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
spec=importlib.util.spec_from_file_location('audit_lex',OUT/'inventory_audit.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
base=json.loads((OUT/'experimental_source_roles_v1.json').read_text());records=[];cards=[]
for i,x in enumerate(base['files']):
 p=Path(x['path']);raw=p.read_bytes();s=raw.decode();code,err=mod.mask_lean(s);lines=s.splitlines();cl=code.splitlines();imports=[]
 for m in mod.IMPORT.finditer(code):
  imports.extend(re.findall(r'[A-Za-z_][\w.]*',m[1]))
 decls=[]
 for m in mod.DECL.finditer(code):
  n=code.count('\n',0,m.start())+1;end=code.find(':=',m.end());end2=code.find('\n\n',m.end());end=min(v for v in [end,end2,len(code)] if v>=m.end());decls.append({'kind':m[1],'name':m[2],'line':n,'statement_excerpt':' '.join(s[m.start():end].split())[:450]})
 commands=[]
 for n,l in enumerate(cl,1):
  if re.match(r'\s*#(print|check|eval|synth|reduce)',l):commands.append({'line':n,'code':lines[n-1][:300]})
 flags=[{'line':code.count('\n',0,m.start())+1,'token':m[0],'code':lines[code.count('\n',0,m.start())][:250]} for m in mod.RISK.finditer(code)]
 # Locate same-basename current source to distinguish snapshots from absent modules.
 targets=[ROOT/'LonelyRunnerFresh/Fresh'/p.name,ROOT/'LonelyRunner/LonelyRunner/LRC/Spec'/p.name,ROOT/'LonelyRunner/LonelyRunner/LRC/ConstructionN'/p.name]
 current=[]
 for q in targets:
  if q.is_file():
   b=q.read_bytes();c,_=mod.mask_lean(b.decode());current.append({'path':str(q),'sha256':hashlib.sha256(b).hexdigest(),'same_comment_string_masked_code':re.sub(r'\s+','',c)==re.sub(r'\s+','',code),'same_without_print_commands':re.sub(r'\s+','',re.sub(r'(?m)^\s*#print[^\n]*','',c))==re.sub(r'\s+','',re.sub(r'(?m)^\s*#print[^\n]*','',code))})
 rec=dict(x,source_index=i,bytes=len(raw),sha256_current=hashlib.sha256(raw).hexdigest(),baseline_hash_matches=hashlib.sha256(raw).hexdigest()==x['sha256'],lexer_errors=err,imports=imports,namespaces=re.findall(r'(?m)^\s*namespace\s+(\S+)',code),declarations=decls,commands=commands,flags=flags,current_same_basename=current,nonempty_code_lines=sum(bool(l.strip()) for l in cl))
 records.append(rec)
 if x['status']=='exact_current_duplicate':continue
 h=re.search(r'/-!(.*?) -/',s,re.S) or re.search(r'/-!(.*?)-/',s,re.S)
 header=' '.join(h[1].split())[:360] if h else ''
 cards.append(f"ID {i} {p.relative_to(ROOT)} {len(raw)} bytes\nIMPORTS {','.join(imports)}; NS {','.join(rec['namespaces'])}; DECLS {len(decls)}; COMMANDS {len(commands)}; FLAGS {flags[:3]}; CURRENT {[q['path'].split('/')[-1] for q in current]}\nHEADER {header}\nFIRST {[(d['kind'],d['name'],d['statement_excerpt'][:130]) for d in decls[:2]]}\nLAST {[(d['kind'],d['name'],d['statement_excerpt'][:180]) for d in decls[-3:]]}\nCOMMANDS {commands[:3]}\n")
(OUT/'experimental_role_extraction_v1.json').write_text(json.dumps({'scope':'All 224 baseline files; static lexing and current filename comparison, no proof replay','files':records},indent=2));(OUT/'experimental_role_cards_v1.txt').write_text('\n'.join(cards));print('records',len(records),'distinct cards',len(cards))
