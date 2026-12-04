"""Independent full-leaf vertex arithmetic for two recovered existing window types."""
from pathlib import Path
from fractions import Fraction as Q
import itertools,json,hashlib
P=Path(__file__).resolve().parent;R=P.parents[1]
source=R/'experiments/n8/bandwin2941_35_37_window_manifest_v1.json';b=source.read_bytes();m=json.loads(b)
branches=[dict(name='h1_nonnegative',na=49,ka=6,nb=7,kb=4,j=[0,0,0,0,0,1,6],hv2_ge_coeff=7),dict(name='h1_nonpositive',na=17,ka=4,nb=119,kb=6,j=[0,1,1,1,2,2,14],hv2_ge_coeff=-17)]
records=[]
for leaf in m['failed']:
 D=leaf['D'];n=leaf['n'];assert D>0 and len(n)==6
 corners=[(Q(1),)+tuple(Q(x+v,D) for x,v in zip(n,bits)) for bits in itertools.product((0,1),repeat=6)]
 lo=min(g[6]-7*g[4] for g in corners);hi=max(g[6]-7*g[4] for g in corners);assert lo<0<hi
 checks=[]
 for t in branches:
  na,ka,nb,kb,j=[t[k] for k in ['na','ka','nb','kb','j']]
  marg=[]
  for g in corners:
   assert all(v>0 for v in g)
   vals=[na*g[0]-g[ka],7*g[kb]-nb*g[0]]+[na*g[i]-(8*j[i]+1)*g[ka] for i in range(7)]+[(8*j[i]+7)*g[kb]-nb*g[i] for i in range(7)]
   assert all(x>=0 for x in vals),(leaf,t,g,vals)
   assert nb*g[ka]-na*g[kb]==t['hv2_ge_coeff']*(g[6]-7*g[4])
   marg.append(vals)
  checks.append(dict(branch=t['name'],whole_box_linear_margins=[str(min(x[i] for x in marg)) for i in range(16)],hv2='exact sign identity at all corners and by coefficient identity throughout'))
 records.append(dict(leaf=leaf['leaf'],D=D,n=n,h1_range=[str(lo),str(hi)],branches=checks))
assert len(records)==234
out=dict(status='all234wholeleaf_vertex_checks_passed',source=str(source),sha256=hashlib.sha256(b).hexdigest(),branches=branches,leaves=len(records),vertices_per_leaf=64,branch_vertex_checks=len(records)*64*2,records=records,interpretation='hv1,3,4,5 are linear and nonnegative at every full-box corner, hence throughout the box. hv2 is exactly a signed multiple of h1, so sign cases exhaust every leaf including equality. Pinned coordinate1 and positive denominators checked.',boundary='Independent exact integer/Fraction transcription of SideWindowCertV fields; no Lean record constructed, no fresh source theorem acceptance or universal band-bank integration inferred.')
f=P/'batch6_caps_independent_vertex_v1.json';assert not f.exists();f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k not in ['records','branches']},indent=2))
