from pathlib import Path
import json,subprocess,collections,hashlib,re,importlib.util,datetime
R=Path('/Users/trentpalelei/Desktop/Math Ex');P=R/'reports/n8_exhaustive_audit_2026_12_01';dest=P/'batch6_tail_helper_sources_v1';dest.mkdir(exist_ok=True)
H=json.loads((P/'historical_only_blobs_v1.json').read_text());A=json.loads((P/'historical_artifact_identity_reconciliation_v1.json').read_text())['matches']
names=['bandClearPoint_of_twoFast_cap47','large_prefix_of_failure','four_slow_above47_of_failure','large_prefix_of_failure_above2048','bandClearPoint_of_fifth_cap108'];pat=re.compile(r'\b(?:'+'|'.join(names)+r')\b')
sp=importlib.util.spec_from_file_location('inv',P/'inventory_audit.py');inv=importlib.util.module_from_spec(sp);sp.loader.exec_module(inv)
by=collections.defaultdict(list)
for oid,locs in H.items():by[locs[0]['repository']].append(oid)
rows=[]
for repo,oids in by.items():
 p=subprocess.run(['git','-C',repo,'cat-file','--batch'],input=('\n'.join(oids)+'\n').encode(),capture_output=True,check=True);at=0
 for expected in oids:
  end=p.stdout.index(b'\n',at);oid,kind,size=p.stdout[at:end].decode().split();assert expected==oid and kind=='blob';data=p.stdout[end+1:end+1+int(size)];at=end+1+int(size)+1
  if not pat.search(data.decode()):continue
  text=data.decode();code,err=inv.mask_lean(text);matches=[{'name':m.group(),'line':code.count('\n',0,m.start())+1} for m in pat.finditer(code)]
  if not matches:continue
  out=dest/(oid+'.lean');out.write_bytes(data)
  rows.append({'oid':oid,'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'locations':H[oid],'current_artifact_paths':A.get(oid,{}).get('current_artifact_paths',[]),'saved_source':str(out),'matches':matches,'lexer_errors':err})
 assert at==len(p.stdout)
report={'rules':[13,17,18,20,22],'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'All558 historical-only blobs in existing21-ref-tree identity index; historical-only means not3proofroot baseline, not lost. Matching blobs saved read-only under audit report directory.','scanned_blobs':len(H),'names':names,'historical_candidates':rows}
(P/'batch6_tail_helper_candidate_manifest_v1.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
for r in rows:print(r['oid'],r['locations'][0]['path'],r['matches'])
print('Total candidate blobs',len(rows))
