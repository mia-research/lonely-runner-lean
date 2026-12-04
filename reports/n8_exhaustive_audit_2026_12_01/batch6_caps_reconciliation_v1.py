"""Audit fixed234storedleaves against TWO EXISTING plane-type domains.
No producer/search/cascade checker is imported or executed; no arrangement traces generated.
Exact linear-box bounds are source-domain arithmetic, not Lean acceptance.
"""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib,sqlite3,datetime,collections,pickle,io,re
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent;X=R/'experiments/n8';F=R/'LonelyRunnerFresh/Fresh'
C=sqlite3.connect('file:'+str(O/'audit.sqlite')+'?mode=ro',uri=True);B=dict(C.execute('select path,sha256 from files'));W=collections.defaultdict(list)
for scope,item,kind,status,evidence in C.execute('select * from workitems'):
 if scope=='fresh':W[item].append(dict(check_kind=kind,status=status,evidence=evidence))
C.close();A={x['path']:x for x in map(json.loads,(O/'artifact_manifest.jsonl').read_text().splitlines())};evidence={}
def ev(p):
 raw=p.read_bytes();h=hashlib.sha256(raw).hexdigest();bs=B.get(str(p),A.get(str(p),{}).get('sha256'));evidence[str(p)]={'path':str(p),'bytes':len(raw),'sha256':h,'baseline_sha256':bs,'baseline_match':h==bs,'mtime_ns':p.stat().st_mtime_ns};return raw
manifest=json.loads(ev(X/'bandwin2941_35_37_window_manifest_v1.json'));failed=manifest['failed'];assert len(failed)==234 and all(r['why']=='caps' for r in failed)
def leaves(p):
 s=ev(p).decode();rows=[]
 for line in s.splitlines():
  if line.strip():v=list(map(int,line.split()));rows.append((v[0],tuple(v[1:])))
 return rows
old=leaves(X/'frontier_box_dfs_v1_leaves64_35_37_wleaves_64.txt');original=leaves(X/'frontier_box_dfs_v1_leaves64_35_37.txt');assert len(old)==len(set(old))==290 and len(original)==377
# Data-only unpickling: Counter is the only allowed global. No script/code executes.
class DataOnly(pickle.Unpickler):
 def find_class(self,module,name):
  if (module,name)==('collections','Counter'):return collections.Counter
  raise ValueError('unexpected pickle global '+module+'.'+name)
raw=ev(X/'frontier_plane_census_v1.pkl');stored=DataOnly(io.BytesIO(raw)).load();expected={(((0,'+'),),((49,5),(7,3),(1,1,1,1,9,49))):290,(((0,'-'),),((17,3),(119,5),(9,9,9,17,17,113))):290};assert dict(stored)==expected
# Translate the stored six-reading entry-numerator records to existing Fin7 API fields.
types=[{'name':'existing_h1_positive','stored_path':[[0,'+']],'na':49,'ka':6,'nb':7,'kb':4,'j':[0,0,0,0,0,1,6],'side_a':[0,0,0,0,7,0,-1],'side_hv2_multiplier':7,'window':'[49/g6,7/g4]','source_record_count':290}, {'name':'existing_h1_negative','stored_path':[[0,'-']],'na':17,'ka':4,'nb':119,'kb':6,'j':[0,1,1,1,2,2,14],'side_a':[0,0,0,0,-7,0,1],'side_hv2_multiplier':17,'window':'[17/g4,119/g6]','source_record_count':290}]
def coeff(terms):
 c=[0]*7
 for i,a in terms:c[i]+=a
 return c
def linear_max(c,lo,hi):return sum((Q(a)*(hi[i] if a>0 else lo[i]) for i,a in enumerate(c)),Q())
def field_audit(t,lo,hi):
 na,ka,nb,kb=t['na'],t['ka'],t['nb'],t['kb'];rows=[]
 fields=[('hv1',coeff([(ka,1),(0,-na)])),('hv3',coeff([(0,nb),(kb,-7)]))]+[(f'hv4_{i}',coeff([(ka,8*j+1),(i,-na)])) for i,j in enumerate(t['j'])]+[(f'hv5_{i}',coeff([(i,nb),(kb,-(8*j+7))])) for i,j in enumerate(t['j'])]
 for name,c in fields:
  m=linear_max(c,lo,hi);rows.append({'field':name,'linear_coefficients':c,'exact_box_max':str(m),'margin':str(-m),'holds_for_entire_closed_box':m<=0})
 c=coeff([(kb,na),(ka,-nb)]);assert c==[t['side_hv2_multiplier']*a for a in t['side_a']]
 rows.append({'field':'hv2','linear_coefficients':c,'derivation':'exactly '+str(t['side_hv2_multiplier'])+' times side_a dot g <=0; hence holds on closed side','holds_for_entire_closed_side':True})
 assert all(r.get('holds_for_entire_closed_box',True) for r in rows)
 return {'positive_denominator_lower_faces':str(lo[ka])+', '+str(lo[kb]),'hp0':lo[0]==hi[0]==1,'hlo':all(a<=b for a,b in zip(lo,hi)),'hposlo':all(a>=0 for a in lo),'hposka':lo[ka]>0,'hposkb':lo[kb]>0,'fields':rows,'conclusion':'existing SideWindowCertV field inequalities hold mathematically; no Lean record instantiated/replayed'}
lo=[Q(1)]+[min(Q(r['n'][i],r['D']) for r in failed) for i in range(6)];hi=[Q(1)]+[max(Q(r['n'][i]+1,r['D']) for r in failed) for i in range(6)]
hull={'lo':list(map(str,lo)),'hi':list(map(str,hi)),'type_domain_audits':{t['name']:field_audit(t,lo,hi) for t in types}}
# Upper bounds ensuring that, on the wrong strict side, the rival endpoint falls in the indicated OPEN bad lap.
pos_rival=coeff([(4,49),(6,-9)]);neg_rival=coeff([(6,17),(4,-121)]);assert linear_max(pos_rival,lo,hi)<0 and linear_max(neg_rival,lo,hi)<0
rival={'positive_candidate_when_h1_negative':{'point':'R=49/g6','feature':'7<g4*R<9, so reading g4 lies in its lap1 open bad zone','upper_bound_coefficients':pos_rival,'exact_max':str(linear_max(pos_rival,lo,hi)),'lower_bound_derivation':'h1<0 means 7*g4>g6, hence49*g4>7*g6'},'negative_candidate_when_h1_positive':{'point':'R=17/g4','feature':'119<g6*R<121, so reading g6 lies in its lap15 open bad zone','upper_bound_coefficients':neg_rival,'exact_max':str(linear_max(neg_rival,lo,hi)),'lower_bound_derivation':'h1>0 means g6>7*g4, hence17*g6>119*g4'}}
ledger=[]
for r in failed:
 D,n=r['D'],tuple(r['n']);ll=[Q(1)]+[Q(k,D) for k in n];hh=[Q(1)]+[Q(k+1,D) for k in n];hmin=ll[6]-7*hh[4];hmax=hh[6]-7*ll[4];assert hmin<0<hmax and (D,n) in set(old) and (D,n)==original[r['leaf']]
 ledger.append({'stored_leaf_id':r['leaf'],'D':D,'n':list(n),'source_status':'caps in current35_37windowmanifest','old290planeinput_member':True,'exact_identity_to_original377_leaf_index':True,'lo':list(map(str,ll)),'hi':list(map(str,hh)),'h1_range':[str(hmin),str(hmax)],'feature':'entire closedleaf strictlystraddles existing h1 tieplane; the two stored witness-window orderings change sign there','within_common_audited_hull':all(a<=b<=c<=d for a,b,c,d in zip(lo,ll,hh,hi)),'type_domain_audits':{t['name']:field_audit(t,ll,hh) for t in types},'forcing':'h1>=0 supplies R=49/g6; h1<=0 supplies R=17/g4; exactgap inequalities imply all7readingsclear and R in[1,7]. Existing noovershoot/cascadebridge boundsactualfirstlanding bythat suppliedclearpoint, conditional onlyonrealarrangement normalization.','mechanism_comparison':'same h1 plane-dependent pair of variable windows recorded for all290oldplaneleaves; no newcase/type discovered','continuous_domain_status':'allrealg in storedclosedleaf, either side including plane equality, established by exactlinear bounds; not Leanreplayed/newnamedcertificate','representative_point_trace_status':'nonegenerated or attributed to this leaf; historical6000-neighborhood aggregate not perleaf evidence','exact_cascade_word_status':'not established for entire leaf; selectedclearpoint not asserted equal actualfirstlanding','rule22_domain_forcing_status':'understood at retained-window and forcedlanding-bound level; exactsetterword/firstendpoint classification notclaimed'})
for rel in ['frontier_plane_census_v1.out','frontier_close_plane128_35_37.out','frontier_plane_census_v1.py','frontier_plane_cert_v1.py','frontier_window_cert_v1.py','frontier_mech_v1.out','frontier_mech2_v1.out','frontier_type_dump_v1.json','frontier_type_nbhd_cascade_v1.py','frontier_type_nbhd_cascade_v1_above25.out','frontier_type_nbhd_cascade_v1_lap3.out','bandwindow_1723_gen_v1.py']:ev(X/rel)
for n in ['SideWindowCert','CarveExclusionCerts','BandCertDataExt','BandComp','FilterAssembly','FrontierFamilyCap']:
 ev(F/(n+'.lean'))
ev(R/'docs/n8/RUNNING_LOG_order8_v1.md')
read_drift=[p for p,e in evidence.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest()!=e['sha256']]
result={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'exact domain reconciliation of fixed234storedcaps leaves with2existing types; no producer/checker/cascade generator or Lean executed','counts':{'current_failed_leaves':len(failed),'old_plane_leaves':len(old),'identity_join':len(ledger),'strict_h1_straddlers':len(ledger),'whole_closed_leaf_two_side_domain_pass':len(ledger),'new_point_traces':0,'new_Lean_records':0},'existing_types':types,'stored_pickle_keys_and_counts':[{'path':str(k[0]),'type':str(k[1]),'count':v} for k,v in stored.items()],'bounding_hull':hull,'rival_candidate_obstruction':rival,'window_width_identities':{'positive':'7*h1/(g4*g6)','negative':'-17*h1/(g4*g6)'},'typed_api':{'source':'Fresh.SideWindowCert','structure_line':1160,'window_line':1230,'clear_line':1252,'noCarve_line':1285,'current_record_status':'genericAPIexists; no new or identified matching current named per234/hullrecord supplied by thisaudit','root_replay_snapshot':W['Fresh.SideWindowCert']},'ledger':ledger,'evidence_files':list(evidence.values()),'baseline_drift':[p for p,e in evidence.items() if not e['baseline_match']],'read_run_drift':read_drift}
(O/'batch6_caps_reconciliation_v1.json').write_text(json.dumps(result,indent=2));(O/'batch6_caps_plane_record_v1.json').write_text(json.dumps({'existing_types':types,'hull':hull,'rival':rival,'status':'audit arithmetic only, not generated Lean certificate'},indent=2));print(json.dumps({k:v for k,v in result.items() if k in ['observed_utc','scope','counts','baseline_drift','read_run_drift']},indent=2))
