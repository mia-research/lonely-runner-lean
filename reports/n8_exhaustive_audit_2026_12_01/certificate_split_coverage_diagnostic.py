"""Read-only exact box-subtraction diagnostic, not a search regeneration.
Half-open boxes decide positive-volume coverage; missing interior witness is
checked against CLOSED original piece faces separately.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,datetime
ROOT=Path('/Users/trentpalelei/Desktop/Math Ex');OUT=ROOT/'reports/n8_exhaustive_audit_2026_12_01'
paths=['experiments/n8/bandwin_2529_split_leaves_v1.json','experiments/n8/bandwin_2529_resisters_v1.json','experiments/n8/bandwin_2529_pieces_v2.jsonl']
inputs={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
leaves=json.loads((ROOT/paths[0]).read_text());roots=json.loads((ROOT/paths[1]).read_text());main=[json.loads(l) for l in (ROOT/paths[2]).read_text().splitlines() if l.strip()]
def box(p):return tuple((F(p['K'][i],p['D']),F(p['K'][i]+p['W'][i],p['D'])) for i in range(1,7))
L=[box(p) for p in leaves];M=[box(p) for p in main]
def intersects(a,b):return all(max(x[0],y[0])<min(x[1],y[1]) for x,y in zip(a,b))
def subtract(a,b):
 if not intersects(a,b):return [a]
 rem=list(a);out=[]
 for i,(lo,hi) in enumerate(b):
  x,y=rem[i]
  if x<lo:
   c=list(rem);c[i]=(x,lo);out.append(tuple(c));rem[i]=(lo,y);x=lo
  if hi<y:
   c=list(rem);c[i]=(hi,y);out.append(tuple(c));rem[i]=(x,hi)
 return out
results=[]
for k in roots[:20]:
 target=tuple((F(v),F(v+1)) for v in k); rel=[b for b in L if intersects(target,b)];holes=[target]
 for b in rel:
  holes=[h2 for h in holes for h2 in subtract(h,b)]
  if not holes:break
 if holes:
  def sorted_interior(h):
   prefix=[];v=F(0)
   for lo,hi in h:v=max(v,lo);prefix.append(v)
   gaps=[hi-v for (lo,hi),v in zip(h,prefix)]
   if min(gaps)<=0:return None
   eps=min(gaps)/20;x=[];v=F(0)
   for lo,hi in h:v=max(lo,v)+eps;x.append(v)
   assert all(lo<v<hi for v,(lo,hi) in zip(x,h)) and all(a<b for a,b in zip(x,x[1:]))
   return tuple(x)
  sorted_candidates=[(h,sorted_interior(h)) for h in holes]
  sorted_candidates=[(h,w) for h,w in sorted_candidates if w is not None]
  h,w=sorted_candidates[0] if sorted_candidates else (holes[0],tuple((lo+hi)/2 for lo,hi in holes[0]))
  in_closed=lambda b:all(lo<=x<=hi for x,(lo,hi) in zip(w,b))
  assert not any(in_closed(b) for b in L)
  relevant_main=[b for b in M if intersects(target,b)]
  both=[target]
  for b in rel+relevant_main:
   both=[h2 for h in both for h2 in subtract(h,b)]
   if not both:break
  rr={'root':k,'resister_pieces_intersecting':len(rel),'positive_volume_holes':len(holes),'witness':['1']+[str(x) for x in w],'witness_strictly_increasing':all(a<b for a,b in zip(w,w[1:])),'witness_in_any_closed_resister_piece':False,'witness_in_any_closed_main_piece':any(in_closed(b) for b in M),'combined_positive_volume_holes':len(both)}
  if both:
   wh=next((w for h in both if (w:=sorted_interior(h)) is not None),tuple((lo+hi)/2 for lo,hi in both[0]));assert not any(all(lo<=x<=hi for x,(lo,hi) in zip(wh,b)) for b in L+M)
   rr['combined_hole_witness']=['1']+[str(x) for x in wh]
  results.append(rr);break
 else:results.append({'root':k,'resister_pieces_intersecting':len(rel),'positive_volume_holes':0})
for rr in results:
 if 'combined_hole_witness' not in rr:continue
 g=list(map(F,rr['combined_hole_witness']));R=F(1);trace=[]
 for n in range(1000):
  blocked=[]
  for i,d in enumerate(g):
   z=(d*R+1)//8
   if abs(d*R-8*z)<1:blocked.append((i+1,int(z),F(8*z+1)/d))
  if not blocked:break
  new=max(x[2] for x in blocked);assert new>R
  trace.append({'R':str(R),'blocked':[{'reading_rank':i,'lap':z,'exit':str(e)} for i,z,e in blocked],'forced_next':str(new)})
  R=new
 else:raise RuntimeError('Diagnostic safety limit; undecided')
 offsets=[d*R-8*((d*R+4)//8) for d in g]
 assert all(abs(x)>=1 for x in offsets)
 rr['cascade_from_R1']={'trace':trace,'landing':str(R),'exact_offsets':[str(x) for x in offsets],'all_clear':True,'claim':'Point check only; does not classify every omitted point.'}
report={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'input_sha256':inputs,'method':'Exact rational rectangle subtraction; closed-face membership rechecked for witness against every piece; first 20 roots at most, stops at first hole','results':results,'scope':'Resister and main window-piece union only. Does not test other certificate types, prove failure of isolation, or invalidate conditional Lean piece theorems.'}
(OUT/'certificate_split_coverage_diagnostic.json').write_text(json.dumps(report,indent=2));print(json.dumps(report,indent=2))
