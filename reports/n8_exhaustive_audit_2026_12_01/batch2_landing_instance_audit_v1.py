"""Read existing landing certificate source statements; no generator or Lean runs."""
from pathlib import Path
from fractions import Fraction
import collections,hashlib,json,re,sqlite3

ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
db=sqlite3.connect(OUT/'audit.sqlite');base=dict(db.execute('select path,sha256 from files'))
ledger=json.load(open(OUT/'certificate_instance_ledger.json'))
NS=re.compile(r'(?m)^namespace (Fresh\.(Cert|CertRR|CertRS)\.([\w]+))\s*$')
NUM=re.compile(r'\(\s*(-?\d+)\s*(?:/\s*(\d+)\s*)?:\s*ℝ\s*\)')

def nums(text):
    return [str(Fraction(int(m.group(1)),int(m.group(2) or 1))) for m in NUM.finditer(text)]
def vec(block,name):
    m=re.search(r'(?m)^(?:noncomputable )?def '+name+r'\s*:[^\n]*:= !\[(.*?)\]\s*$',block)
    if m is None:raise ValueError('missing vector '+name)
    return nums(m.group(1))
def blockdecl(block,name):
    m=re.search(r'(?m)^theorem '+name+r'\b',block)
    if m is None:raise ValueError('missing declaration '+name)
    end=re.search(r'(?m)^(?:theorem |noncomputable def |def |#print axioms |end Fresh\.)',block[m.end():])
    return block[m.start():m.end()+end.start() if end else len(block)]

counts=collections.Counter();kinds=collections.Counter();proofs=collections.Counter();issues=[];sources=[]
radii=collections.defaultdict(list)
with (OUT/'batch2_landing_instances_v1.jsonl').open('w') as out:
 for f in ledger['files']:
    path=ROOT/f['path'];data=path.read_bytes();text=data.decode();sha=hashlib.sha256(data).hexdigest()
    namespaces=list(NS.finditer(text));source_issues=[]
    if len(namespaces)!=len(f['instances']):source_issues.append('namespace_count_differs_from_prior_ledger')
    if base.get(str(path))!=sha:source_issues.append('source_hash_drift')
    sources.append({'path':str(path),'sha256':sha,'matches_census':base.get(str(path))==sha,'instances':len(namespaces),'issues':source_issues})
    for n,ns in enumerate(namespaces):
      end=text.find('\nend '+ns.group(1),ns.end())
      if end<0:raise ValueError('namespace end missing '+ns.group(1))
      block=text[ns.end():end];errors=[]
      try:
       arr=blockdecl(block,'inst_arr');inst=blockdecl(block,'inst');cov=blockdecl(block,'cov')
       radius_literal=re.search(r'\(hη : η ≤ (.*?)\) \(hv :',arr).group(1)
       radius=nums(radius_literal)[0]
       subject=int(re.search(r'IsolatedAt v \((\d+) : Fin 8\)',arr).group(1))
       m=int(re.search(r'∃ c₀ : Fin (\d+)',arr).group(1))
       header=arr.splitlines()[0]
       expected='theorem inst_arr (v : Fin 8 → ℝ) (η : ℝ) (hη : η ≤ '+radius_literal+') (hv : ∀ j, |v j - sv j| ≤ η) :'
       if header!=expected:errors.append('caller_header_shape_differs')
       if 'IsLeast {t : ℝ | 0 < t ∧ IsolatedAt v' not in arr:errors.append('least_positive_isolation_shape_differs')
       if '∀ c, c < c₀ → ¬ Alive' not in arr:errors.append('first_alive_shape_differs')
       kind='landing_cert_alive' if re.search(r'\blanding_cert_alive\b',inst) else 'landing_cert'
       if not re.search(r'\b'+kind+r' '+str(m)+r' ',inst):errors.append('constructor_application_shape_differs')
       body=arr.split(':= by',1)[1]
       body_normal=re.sub(r'\(\d+ : Fin 8\)','(<subject> : Fin 8)',body)
       body_hash=hashlib.sha256(' '.join(body_normal.split()).encode()).hexdigest()
       speeds=vec(block,'sv');readings=vec(block,'pr');sg=re.search(r'(?m)^def sg : Fin 7 → Fin 8 := !\[(.*?)\]',block)
       indices=[int(x.strip()) for x in sg.group(1).split(',')]
       if len(speeds)!=8 or len(readings)!=7 or indices!=[i for i in range(8) if i!=subject]:errors.append('vector_or_index_shape_differs')
       if [str(abs(Fraction(speeds[i])-Fraction(speeds[subject]))) for i in indices]!=readings:errors.append('baseline_reading_identity_mismatch')
       if Fraction(radius)<=0:errors.append('nonpositive_radius')
       comps={name:vec(block,name) for name in ['aV','bV','dV','TV']}
       if any(len(v)!=m for v in comps.values()):errors.append('component_vector_length_mismatch')
       epsilon=nums(re.search(r'\(hε : ε ≤ (.*?)\) \(hdev :',inst).group(1))[0]
       if Fraction(epsilon)!=2*Fraction(radius):errors.append('reading_vs_speed_radius_mismatch')
       H=nums(re.search(r'(?m)^noncomputable def HV : ℝ := (.*)',block).group(1))[0]
       checked_names=['hp','hab','hd0','hdP','haP','hT','hZ','hE','hcls','hEXne','hENne','hEXdef','hENdef','hsepL','hHL','cov']
       for name in checked_names:
        if not re.search(r'(?m)^theorem '+name+r'\b',block):errors.append('missing_local_premise_proof:'+name)
       if kind=='landing_cert_alive' and not re.search(r'(?m)^theorem hexl\b',block):errors.append('missing_alive_proof')
       row={'declaration':ns.group(1)+'.inst_arr','family':ns.group(2),'path':str(path),'source_sha256':sha,
          'line':text.count('\n',0,ns.end())+1+block.count('\n',0,block.index(arr)),
          'baseline_speeds':speeds,'subject_index':subject,'reader_indices':indices,'baseline_readings':readings,
          'speed_radius':radius,'reading_radius':epsilon,'components':m,'component_data':comps,'horizon':H,
          'caller_premises':['η ≤ speed_radius','∀ j, |v j - baseline_speeds j| ≤ η'],
          'guarantee':'First alive component c0 exists; mxOf of its exit cluster is the least positive isolated instant for subject.',
          'local_existence_constructor':kind,'statement':arr.split(':= by',1)[0].strip(),
          'normalized_arr_proof_sha256':body_hash,'local_coverage_statement':cov.split(':= by',1)[0].strip(),
          'source_checks':errors,'verification':'source statement/template inspection, not per-instance Lean replay'}
       out.write(json.dumps(row,ensure_ascii=False)+'\n')
       counts[ns.group(2)]+=1;kinds[(ns.group(2),kind)]+=1;proofs[body_hash]+=1;radii[ns.group(2)].append(Fraction(radius))
      except Exception as e:errors.append('parse_error:'+repr(e))
      if errors:issues.append({'namespace':ns.group(1),'path':str(path),'issues':errors})
summary={'scope':'All namespace instances in existing Cert/CertRR/CertRS instance ledger, exact source-domain extraction; no Lean or generator execution',
 'families':dict(counts),'total_instances':sum(counts.values()),'source_files':len(sources),
 'constructors':{family:{kind:n for (f,kind),n in kinds.items() if f==family} for family in counts},
 'radii':{f:{'min':str(min(v)),'max':str(max(v)),'distinct':len(set(v))} for f,v in radii.items()},
 'normalized_arr_proof_shapes':dict(proofs),'issues':issues,'source_drift':[s['path'] for s in sources if not s['matches_census']]}
(OUT/'batch2_landing_instance_summary_v1.json').write_text(json.dumps(summary,indent=2)+'\n')
(OUT/'batch2_landing_instance_sources_v1.json').write_text(json.dumps(sources,indent=2)+'\n')
print(json.dumps(summary,indent=2))
