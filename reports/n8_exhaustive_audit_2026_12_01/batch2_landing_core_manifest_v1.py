"""Read-only statement/premise evidence for landing semantics review."""
from pathlib import Path
import hashlib,importlib.util,json,re,sqlite3
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
sp=importlib.util.spec_from_file_location('inv',OUT/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
db=sqlite3.connect(OUT/'audit.sqlite');baseline=dict(db.execute('select path,sha256 from files'))
replays=json.load(open(OUT/'isolated_replay.json'))['modules']
choices={
 'LandingRule':['Alive','landing_rule','landing_isLeast','landing_nonvacuous'],
 'Localisation':['distInt_le','isolatedAt_iff','exists_opening_of_lonely','localisation','certificate_clear_iff','certificate_iff','certificate_periodic'],
 'LandingCert':['mxOf','mnOf','landing_cert','landing_cert_alive','zone_kill_gen','iso_iff_readings','reading_dev'],
 'WindowGeneral':['window_iffP','window_iff_maxminP'],
 'CarveExclusionCerts':['clearAt_R_iff','FixedClearCert','fixedClear_clear','fixedClear_noCarve'],
 'BandNoCarve':['BandRange','BandClearPoint','BandCertData','clearPoint_of_bandCert','outsideBelow17_of_bandData'],
 'LandingGeneral':['AliveG','landing_general'],
 'LocalDisplacement':['LDC','landing_general_ldc'],
 'LandingArrangement':['ordered_nbhd','pOf','landing_arrangement'],
 'LandingPath':['landing_arrangement_ldc','isoSet_nbhd_of_ldc'],
 'EndLanding':['end0_first_lonely','alive_or','end0_exists_first_lonely'],
 'experiments/n8/obligation_audit_2026_11_11/BandCertSemantics':['bandCertData_iff_clear']}
declpat=re.compile(r'(?m)^(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma|def|structure)\s+([\w.]+)')
records=[]
for key,names in choices.items():
 p=ROOT/(key+'.lean' if key.startswith('experiments/') else 'LonelyRunnerFresh/Fresh/'+key+'.lean')
 data=p.read_bytes();text=data.decode();code,errors=inv.mask_lean(text);ds=list(declpat.finditer(code));blocks=[]
 for i,m in enumerate(ds):
  if m.group(1) not in names:continue
  end=ds[i+1].start() if i+1<len(ds) else len(code);body=text[m.start():end];cb=code[m.start():end]
  stop=cb.find(':=');stmt=body[:stop].strip() if stop>=0 else body.strip()
  blocks.append({'name':m.group(1),'line':text.count('\n',0,m.start())+1,'statement':stmt,
   'body_sha256':hashlib.sha256(body.encode()).hexdigest(),'source_excerpt':body})
 sha=hashlib.sha256(data).hexdigest();module='Fresh.'+key
 records.append({'path':str(p),'sha256':sha,'bytes':len(data),'matches_lean_census':baseline.get(str(p))==sha if str(p) in baseline else None,
  'source_variable_include_lines':[{'line':n,'code':s} for n,s in enumerate(text.splitlines(),1) if re.match(r'^(?:variable |include |section )',s)],
  'lexer_errors':errors,'declarations':blocks,'requested_names_not_found':sorted(set(names)-{b['name'] for b in blocks}),
  'root_replay_record':{k:v for k,v in replays.get(module,{}).items() if k in ['status','source_sha256','output_sha256','exit_code','log']}})
edges=[]
for row in db.execute("select f.module,i.imported from imports i join files f on f.id=i.file_id where f.surface='fresh' and (i.imported='Fresh.LandingRule' or i.imported='Fresh.LandingCert' or i.imported like 'Fresh.Cert.%' or i.imported like 'Fresh.CertRR.%' or i.imported like 'Fresh.CertRS.%')"):
 edges.append({'consumer':row[0],'import':row[1]})
outside=[x for x in edges if x['import'].startswith(('Fresh.Cert.','Fresh.CertRR.','Fresh.CertRS.')) and not x['consumer'].startswith(('Fresh.Cert.','Fresh.CertRR.','Fresh.CertRS.'))]
(OUT/'batch2_landing_statement_manifest_v1.json').write_text(json.dumps({'verification':'source statements and proof-body inspection; root replay records quoted separately','sources':records},indent=2)+'\n')
(OUT/'batch2_landing_import_consumers_v1.json').write_text(json.dumps({'scope':'current baseline Fresh source import graph; not declaration-level dependency export','edges':edges,'outside_family_certificate_imports':outside},indent=2)+'\n')
print('Core sources',len(records),'statements',sum(len(r['declarations']) for r in records),'notfound',[r['requested_names_not_found'] for r in records if r['requested_names_not_found']],'outside family imports',len(outside))
