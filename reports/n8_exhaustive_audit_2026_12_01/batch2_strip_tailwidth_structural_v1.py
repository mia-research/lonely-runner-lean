"""Read-only structural linkage of generated code assertions to root/slice manifests.
Does not evaluate checkCode/checkWCode, regenerate certificates, or run Lean.
"""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict,Counter
from itertools import combinations_with_replacement
from math import comb
import json,re,hashlib,sqlite3,sys,datetime
sys.set_int_max_str_digits(0)
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01';FR=ROOT/'LonelyRunnerFresh/Fresh'
con=sqlite3.connect('file:'+str(OUT/'audit.sqlite')+'?mode=ro',uri=True)
baseline=dict(con.execute('select path,sha256 from files'));con.close()
params={'cap17':(0,17,25),'cap51':(0,51,64),'twofast':(1,17,10),'threefast':(2,17,6)}
roots={a:[(a,)+t for t in combinations_with_replacement(range(a,27),4)] for a in range(1,27)}
assert all(len(ts)==comb(30-a,4) for a,ts in roots.items())
records=[];allissues=[];families={}
for family,directory in [('Strip49',FR/'Strip49')]+[(x,FR/'TailW'/x) for x in params]:
 chunks={};cuts=defaultdict(list);slices={};issues=[];texts={};byfile={}
 for p in sorted(directory.glob('*.lean')):
  raw=p.read_bytes();s=raw.decode();texts[p.name]=s;sha=hashlib.sha256(raw).hexdigest();r={'family':family,'path':str(p.relative_to(ROOT)),'sha256':sha,'baseline_sha256':baseline.get(str(p)),'baseline_match':baseline.get(str(p))==sha,'bytes':len(raw),'imports':re.findall(r'(?m)^import\s+(\S+)',s)}
  if p.name.startswith('Slice'):
   a=int(p.stem[5:]);kind='aggregate';pat=r'\b(?:W?Seg)\s*(?:\(WidthOK\s+\d+\s+\d+\s+\d+\)\s*)?(\d+)\s+0\s+(\d+)'
   steps=[tuple(map(int,m)) for m in re.findall(pat,s)];r['numeric_segment_steps']=steps;r['final_segment_roots']=steps[-1][1] if steps else None
   r['has_whole_slice_length_gate']=bool(re.search(r'exact\s+w?slice_of_seg\s+\w+\s+\(by decide \+kernel\)',s));slices[a]=r
  else:
   hm=re.search(r'(?m)^theorem\s+(\w+)\s*:\s*(codeChunkOK|wChunkOK|checkCode|checkWCode)\s+',s)
   if not hm:r['parse_error']='unrecognized generated assertion';issues.append({'file':p.name,'issue':'unrecognized assertion'});r['kind']='unparsed';records.append(r);continue
   thm,checker=hm[1],hm[2];r.update(theorem=thm,checker=checker)
   tail=s[hm.end():];r['has_kernel_decide']=bool(re.search(r'= true := by decide \+kernel\s*\n',tail))
   if checker.endswith('ChunkOK') or checker=='codeChunkOK':
    kind='regular_chunk';head,body=tail.split('[',1);nums=list(map(int,head.split()));vals=body.split(']',1)[0];cs=re.findall(r'0x[0-9a-fA-F]+',vals)
    assert re.sub(r'0x[0-9a-fA-F]+|[\s,]','',vals)==''
    if family=='Strip49':a,start=nums
    else:
     assert tuple(nums[:3])==params[family];a,start=nums[3:]
    r.update(slice=a,start=start,count=len(cs),code_literal_count=len(cs),code_literals_sha256=hashlib.sha256(vals.encode()).hexdigest())
    chunks[p.name]=r
   else:
    kind='cut_subtree';tm=re.search(r'\(root(?:Of)?\s+(?:\(\s*)?([\d,\s]+)\)',tail);assert tm,(p.name,'root tuple')
    t=tuple(map(int,re.findall(r'\d+',tm[1])));assert len(t)==5
    pm=re.search(r'\[\s*((?:(?:true|false)(?:\s*,\s*)?)*)\s*\]\)\s*(0x[0-9a-fA-F]+)',tail);assert pm,(p.name,'path')
    path=tuple(v=='true' for v in re.findall(r'true|false',pm[1]));nm=re.fullmatch(r'S(\d+)R(\d+)P(\d+)\.lean',p.name);assert nm
    a,start,part=map(int,nm.groups());assert t==roots[a][start]
    if family!='Strip49':assert tuple(map(int,tail.split('(boxAt')[0].split()))==params[family]+(40,)
    else:assert tail.startswith('40 ')
    r.update(slice=a,start=start,count=1,root=list(t),tree_path=list(path),part=part,code_bit_length=int(pm[2],16).bit_length(),code_literal_sha256=hashlib.sha256(pm[2].encode()).hexdigest());cuts[(a,start)].append(r)
   r['kind']=kind;byfile[p.name]=r;records.append(r)
  if p.name.startswith('Slice'):r['kind']=kind;records.append(r)
 # Each cut frontier must be prefix-free and exhaustive as a finite binary partition.
 cutchecks=[]
 for (a,start),items in sorted(cuts.items()):
  ps=[tuple(r['tree_path']) for r in items];prefix_free=len(set(ps))==len(ps) and not any(p[:i] in set(ps) for p in ps for i in range(len(p)))
  kraft=sum((Fraction(1,2**len(p)) for p in ps),Fraction());ok=prefix_free and kraft==1
  cutchecks.append({'slice':a,'root_index':start,'subtrees':len(ps),'prefix_free':prefix_free,'binary_frontier_mass':str(kraft),'complete_finite_partition':ok})
  if not ok:issues.append({'slice':a,'root':start,'issue':'cut paths do not cover full root'})
 manifestchecks=[]
 for a in range(1,27):
  units=[(r['start'],r['count'],r['path']) for r in chunks.values() if r['slice']==a]+[(start,1,'cut-root') for aa,start in cuts if aa==a];units.sort()
  at=0;gaps=[]
  for start,count,name in units:
   if start!=at:gaps.append({'expected_start':at,'actual_start':start,'file':name})
   at=max(at,start+count)
  expected=len(roots[a]);whole=(not gaps and at==expected)
  sc=slices.get(a);aggissues=[]
  if sc:
   if sc['final_segment_roots']!=expected:aggissues.append('final aggregate segment length does not match root enumeration')
   if not sc['has_whole_slice_length_gate']:aggissues.append('missing expected whole-slice length gate')
   for imp in sc['imports']:
    if imp in {'Fresh.TailStrip49Cert','Fresh.TailWidthCert'}:continue
    fn=imp.split('.')[-1]+'.lean'
    if fn not in texts:aggissues.append('missing import '+imp)
   for r in byfile.values():
    if r['slice']==a and not re.search(r'\b'+re.escape(r['theorem'])+r'\b',texts[f'Slice{a:02d}.lean']):aggissues.append('data theorem not referenced '+r['theorem'])
  mc={'slice':a,'expected_roots':expected,'assertion_units':len(units),'source_unit_count':at,'source_indices_contiguous':not gaps,'source_units_cover_all_root_indices':whole,'index_issues':gaps,'aggregate_present':sc is not None,'aggregate_issues':aggissues}
  if family!='Strip49':
   mp=directory/f'manifest_{family}_{a:02d}.json';mc['manifest_present']=mp.exists()
   if mp.exists():
    mb=mp.read_bytes();m=json.loads(mb);mis=[];expected_files=[]
    if (m['which'],m['copies'],m['cap'],m['den'],m['a'])!=(family,)+params[family]+(a,):mis.append('manifest parameter mismatch')
    if m['roots']!=expected:mis.append('manifest roots mismatch')
    if m['fails']:mis.append('manifest declares extraction failures')
    ma=0
    for c in m['chunks']:
     if c['start']!=ma:mis.append('manifest index gap/overlap')
     ma+=c['count']
     fs=c['files'] if c.get('kind')=='cut' else [c]
     for f in fs:
      expected_files.append(f['file']);rr=byfile.get(f['file'])
      if not rr:mis.append('missing source '+f['file']);continue
      if f['thm']!=rr['theorem']:mis.append('theorem mismatch '+f['file'])
      if c.get('kind')=='cut':
       if rr['tree_path']!=f['path'] or rr['root']!=c['root']:mis.append('cut root/path mismatch '+f['file'])
       # Compare the exact stored integer with its literal, without evaluating the checker.
       literal=hex(f['code']);
       if literal not in texts[f['file']]:mis.append('cut code literal mismatch '+f['file'])
      elif (rr['start'],rr['count'])!=(c['start'],c['count']):mis.append('regular start/count mismatch '+f['file'])
    if ma!=expected:mis.append('manifest does not end at full slice')
    present_files={Path(r['path']).name for r in byfile.values() if r['slice']==a}
    if set(expected_files)!=present_files:mis.append('manifest and source file sets differ')
    mc.update(manifest_sha256=hashlib.sha256(mb).hexdigest(),manifest_roots=m['roots'],manifest_fails=m['fails'],manifest_total_leaves=m['total_leaves'],manifest_issues=mis)
  manifestchecks.append(mc)
 families[family]={'source_files':len(texts),'regular_chunks':len(chunks),'cut_roots':len(cuts),'cut_subtrees':sum(map(len,cuts.values())),'aggregate_slices':len(slices),'expected_full_roots':sum(map(len,roots.values())),'source_units_total_roots':sum(c['source_unit_count'] for c in manifestchecks),'slices':manifestchecks,'cut_frontiers':cutchecks,'parse_or_cut_issues':issues}
 old_paths={p for p in baseline if Path(p).parent==directory and p.endswith('.lean')}
 new_paths={str(p) for p in directory.glob('*.lean')}
 families[family]['baseline_source_path_set_difference']={'removed':sorted(old_paths-new_paths),'added':sorted(new_paths-old_paths)}
 allissues.extend({'family':family,**i} for i in issues)
 for sc in manifestchecks:
  for msg in sc.get('manifest_issues',[])+sc['aggregate_issues']:allissues.append({'family':family,'slice':sc['slice'],'issue':msg})
# Keep drift separate from missing outputs: source baseline may include cut subtrees already.
result={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'structural source-data linkage only; checkCode/checkWCode not evaluated and Lean not run','families':families,'issues':allissues,'source_records':records,'source_hash_drift_from_baseline':[r['path'] for r in records if not r['baseline_match']],'current_source_files_absent_from_baseline':[r['path'] for r in records if r['baseline_sha256'] is None]}
(OUT/'batch2_strip_tailwidth_structural_v1.json').write_text(json.dumps(result,indent=2));print(json.dumps({'families':{f:{k:v for k,v in d.items() if k not in {'slices','cut_frontiers'}} for f,d in families.items()},'issues':allissues,'hash_drift':result['source_hash_drift_from_baseline']},indent=2))
