"""Read-only body evidence for the seven frozen lexical markers; exact existing-example diagnostic."""
from pathlib import Path
import sqlite3,json,hashlib,re,math
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
C=sqlite3.connect(f'file:{P / "audit.sqlite"}?mode=ro',uri=True)
rows=[]
for module,path,baseline in C.execute('select module,path,sha256 from files where id in (select file_id from flags)'):
 b=Path(path).read_bytes();text=b.decode();ls=text.splitlines()
 assert hashlib.sha256(b).hexdigest()==baseline
 flags=C.execute('select kind,line from flags where file_id=(select id from files where path=?)',(path,)).fetchall()
 for kind,line in flags:
  starts=[i for i,l in enumerate(ls[:line]) if re.match(r'^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def|lemma)\s+',l)]
  a=starts[-1];ends=[i for i in range(line,len(ls)) if re.match(r'^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def|lemma)\s+',ls[i])];z=ends[0] if ends else len(ls)
  rows.append(dict(module=module,path=path,sha256=baseline,flag=kind,flag_line=line,declaration_line=a+1,excerpt='\n'.join(ls[a:z]),status='source_body_inspected_not_new_Lean_replay'))
# This is the fixed counterexample already printed in the source, not a new population.
def good(s,n,L):return [m for m in range(n*L) if all(1<=(m//(L//v))%n and (m//(L//v))%n+1<n for v in s)]
g,a,n,LG,LA,p=[3],[1,5],3,3,5,2
G,A=good(g,n,LG),good(a,n,LA)
js=[m for m in range(n*LG*LA*p) if m//(LA*p) in G and (m%(n*LG*LA))//LG in A]
t=Q(5,6);u=p*t-(p*t).__floor__()
def dist(x):return min(x-x.__floor__(),x.__ceil__()-x)
assert G==[1,4,7] and A==[7] and not js
assert math.lcm(*g)==LG and math.lcm(*a)==LA and math.gcd(p,LG)==1 and p>1 and n>=3
assert all(dist(v*t)>=Q(1,n) for v in g) and all(dist(v*u)>=Q(1,n) for v in a)
fixed=dict(scope='Existing source counterexample only, no new arrangement population',G_speeds=g,A_speeds=a,n=n,L_G=LG,L_A=LA,p=p,good_G=G,good_A=A,all_90_indices_checked=True,joint_good_indices=js,actual_witness_t=str(t),fract_pt=str(u),G_distances=[str(dist(v*t)) for v in g],A_distances=[str(dist(v*u)) for v in a],feature='Nonempty component good-cell banks have disjoint required refined-index intervals in hard case p<n*LG.',forcing='G fine indices [10,20),[40,50),[70,80); A fine indices [21,24),[66,69); disjoint. Actual clearance exists at boundary t=5/6.',mechanism='Failure of strict sufficient fine-cell alignment, not failure of joint isolation/clearance.',boundary='Exact Python integer/Fraction transcription, not a Lean refutation or proof of downstream theorem falsity.')
# Source call edges, not declaration-level elaborated dependencies.
edges=[('LonelyRunner/LonelyRunner/LRC/Theorem52_Weyl.lean','theorem52_nonempty_structured','joint_fine_cell_exists'),('LonelyRunner/LonelyRunner/LRC/Theorem52_Weyl.lean','theorem52_nonempty_ModDI','theorem52_nonempty_structured'),('LonelyRunner/LonelyRunner/LRC/Theorem52_Weyl.lean','theorem52_nonempty_DI','theorem52_nonempty_structured'),('LonelyRunner/LonelyRunner/LRC/Theorem101_DI.lean','theorem101_DI','theorem52_nonempty_DI'),('LonelyRunner/LonelyRunner/LRC/Theorem111_ModDI.lean','theorem111_ModDI','theorem52_nonempty_ModDI'),('LonelyRunner/LonelyRunner/LRC/Theorem121_Main.lean','theorem121_LRC','theorem101_DI'),('LonelyRunner/LonelyRunner/LRC/Theorem121_Main.lean','theorem121_LRC','theorem111_ModDI')]
root=P.parents[1];calls=[]
for path,caller,callee in edges:
 b=(root/path).read_bytes();ls=b.decode().splitlines();start=next(i for i,l in enumerate(ls) if re.match(r'theorem '+caller+r'\b',l));end=next((i for i in range(start+1,len(ls)) if re.match(r'(?:theorem|def|lemma)\s',ls[i])),len(ls));hits=[dict(line=i+1,text=ls[i],context='\n'.join(ls[max(start,i-2):min(end,i+4)])) for i in range(start+1,end) if re.search(r'\b'+callee+r'\b',ls[i]) and not ls[i].lstrip().startswith('--')];assert hits
 calls.append(dict(path=str(root/path),sha256=hashlib.sha256(b).hexdigest(),caller=caller,callee=callee,body_call_hits=hits))
out=dict(scope='Seven frozen lexical markers resolved to source bodies; no compiler invoked',markers=rows,existing_false_fine_cell_example=fixed,source_call_edges=calls,reused_import_reachability='flag_import_reachability.json',boundary='Lexical native_decide is not itself a printed axiom footprint; source body calls are not fresh acceptance. Source comments1396–1400 claiming independence conflict with actual DI/ModDI body calls. No proof repair.')
f=P/'batch6_flagged_declaration_source_v1.json';assert not f.exists();f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(dict(markers=len(rows),source_call_edges=len(calls),fixed_example=fixed),indent=2))
