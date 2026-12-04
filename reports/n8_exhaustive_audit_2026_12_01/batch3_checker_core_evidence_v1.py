"""Read-only source statements, explicit uses and import closure audit."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,re,sqlite3
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
sp=importlib.util.spec_from_file_location('inv',OUT/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
db=sqlite3.connect(OUT/'audit.sqlite');base=dict(db.execute('select path,sha256 from files'))
g=json.load(open(OUT/'fresh_dependency_graph.json'))
core=['TailStrip49Cover','TailStrip49Cert','TailWidthCert']
helpers={'TailCoverComposition':['tailCell_blocked_iff','tailCell_survives_of_width','tailCell_survives_of_lap'],
 'CarveExclusionCerts':['clearAt_R_iff','inWay_of_zone'],
 'Cascade':['not_inWay_iff','exists_near_int','distInt_eighth_add_int','disparitySet_pos','cascadeFixes_iff_isolation'],
 'KTaxonomy':['distInt_ge_eighth_iff','exists_stabilizesAtMin_of_cascadeFixes'],
 'FilterSkeleton':['window_R_of_phase','phase_of_window_R','landing_window'],
 'FilterAssembly':['cascadeLandsBelow17_of_clearPoint','cascadeSeq_norm','stabilizes_norm'],
 'FrontierFamilyCap':['first_landing_le_lonely'],
 'NativeOrders':['clear_three','clear_four','clear_five','clear_six','clear_seven'],
 'TailStrip49CertCode':None,'TailWidthCertCode':None,'TailStrip49Compute':None}
declpat=re.compile(r"(?m)^(?:(?:private|noncomputable|protected)\s+)*(?:theorem|lemma|def|structure|inductive|abbrev)\s+([\w.']+)")
records=[]
for mod in core+list(helpers):
 p=ROOT/'LonelyRunnerFresh/Fresh'/(mod+'.lean');data=p.read_bytes();text=data.decode();code,errors=inv.mask_lean(text);ds=list(declpat.finditer(code));decls=[]
 for i,m in enumerate(ds):
  names=helpers.get(mod)
  if mod not in core and names is not None and m.group(1) not in names:continue
  end=ds[i+1].start() if i+1<len(ds) else len(code);span=text[m.start():end];clean=code[m.start():end];cut=clean.find(':=');startline=text.count('\n',0,m.start())+1
  decls.append({'name':m.group(1),'line':startline,'statement':span[:cut].strip() if cut>=0 else span.strip(),
    'source_excerpt':span,'body_sha256':hashlib.sha256(span.encode()).hexdigest(),
    'masked_body':clean[cut+2:] if cut>=0 else ''})
 sha=hashlib.sha256(data).hexdigest()
 records.append({'module':'Fresh.'+mod,'path':str(p),'sha256':sha,'matches_census':base.get(str(p))==sha,
  'role':'core' if mod in core else 'inspected helper or code definition',
  'source_variable_include_lines':[{'line':n,'code':s} for n,s in enumerate(text.splitlines(),1) if re.match(r'^(?:variable |include |section )',s)],
  'imports':g.get('Fresh.'+mod,[]),'lexer_errors':errors,
  'lexical_risk_flags':[{'token':m.group(),'line':code.count('\n',0,m.start())+1} for m in inv.RISK.finditer(code)],'declarations':decls})

# Source spellings are evidence, not environment-resolved declaration dependencies.
names={d['name'] for r in records for d in r['declarations']}
for r in records:
 for d in r['declarations']:
  b=d.pop('masked_body');uses=[]
  for name in sorted(names):
   for m in re.finditer(r"(?<![\w'])"+re.escape(name)+r"(?![\w'])",b):
    uses.append({'source_spelling':name,'body_line_offset':b.count('\n',0,m.start())})
  d['inspected_name_occurrences_in_body']=uses

def closure(r):
 s=set();q=[r]
 while q:
  a=q.pop()
  if a in s:continue
  s.add(a);q.extend(g.get(a,[]))
 return s
def path_to(root,target):
 q=collections.deque([[root]]);seen={root}
 while q:
  p=q.popleft()
  if p[-1]==target:return p
  for v in g.get(p[-1],[]):
   if v not in seen:seen.add(v);q.append(p+[v])
 return None
roots=['Fresh.'+x for x in core]+['Fresh.BandNoCarve','Fresh.CarveExclusionCerts','Fresh.FilterAssembly','Fresh.FilterSkeleton','Fresh.ShapeRoot','Fresh.CatalogueCoalescence','Fresh.TailCoverComposition','Fresh.TailStrip49Compute','Fresh.TailStrip49CertCode','Fresh.TailWidthCertCode']
closures={r:closure(r) for r in roots}
lower=['Fresh.NativeOrders','Fresh.Nv_OrdersThreeFourN','Fresh.Nv_RealFiveN','Fresh.Nv_RealSixN','Fresh.Nv_RealSevenN','Fresh.Nv_OrderSevenN']
summary={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'baseline Fresh source import graph, includes root itself; not resolved theorem dependencies',
 'roots':{r:{'count':len(s),'direct_imports':g.get(r,[]),'modules':sorted(s)} for r,s in closures.items()},
 'lower_order_paths':{n:path_to('Fresh.TailWidthCert',n) for n in lower},
 'native_port_modules':sorted(x for x in closures['Fresh.TailWidthCert'] if x.startswith('Fresh.Nv_')),
 'cert_additions_to_cover':sorted(closures['Fresh.TailStrip49Cert']-closures['Fresh.TailStrip49Cover']),
 'width_additions_to_cert':sorted(closures['Fresh.TailWidthCert']-closures['Fresh.TailStrip49Cert'])}
(OUT/'batch3_checker_core_source_statements_v1.json').write_text(json.dumps({'verification':'source inspection and explicit source-spelling occurrences only, not kernel dependency export','sources':records},indent=2)+'\n')
(OUT/'batch3_checker_core_import_roles_v1.json').write_text(json.dumps(summary,indent=2)+'\n')
print('Sources',len(records),'declarations',sum(len(r['declarations']) for r in records),'drift',[r['path'] for r in records if not r['matches_census']])
print('Closures',{r:len(s) for r,s in closures.items()})
print('Paths',summary['lower_order_paths'])
