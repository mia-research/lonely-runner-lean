"""[STEERING ONLY -- floating-point LP, not evidence of any exact claim.]  Order five, brief D.
Steering tool (floats via scipy LP): enumerate cascade cells (word + laps + clear laps) over
1 < b < c < d <= DMAX, a = 1, depth-limited.  At each return node record the LP sup of
R_{i-1}/((11/9)(3/2)^{s-1}); at each landing record the LP sup of the landing.  Every reported
witness here is a float LP point; exact witnesses for every refuted class are in
return_counterexample_v1.py and return_classes_check_v1.py (Fractions).  Exit ties are excluded
(the setter's exit is required strictly larger than every other in-way exit).  Readings are bounded
by DMAX and words by DEPTH: the enumeration says nothing outside those bounds.
Usage: python3 -I return_cells_lp_v1.py DMAX DEPTH"""
from fractions import Fraction as F
import numpy as np, sys, math, collections, itertools
from scipy.optimize import linprog
DMAX=float(sys.argv[1]) if len(sys.argv)>1 else 25
DEPTH=int(sys.argv[2]) if len(sys.argv)>2 else 12
RD=[np.array([0,0,0,1.]),np.array([1,0,0,0.]),np.array([0,1,0,0.]),np.array([0,0,1,0.])]
NAMES="abcd"
base=[]  # (vec, strict) meaning vec.(b,c,d,1) <= 0 (<0 if strict)
base.append((np.array([-1,0,0,1.]),True))   # 1-b<0
base.append((np.array([1,-1,0,0.]),True))   # b-c<0
base.append((np.array([0,1,-1,0.]),True))
base.append((np.array([0,0,1,-DMAX]),False))
def lp_slack(cons):
    # maximize s s.t. vec.x + s*[strict] <= 0 ; s<=1
    A=[];bb=[]
    for v,st in cons:
        A.append(list(v[:3])+([1.0] if st else [0.0])); bb.append(-v[3])
    r=linprog(c=[0,0,0,-1],A_ub=A,b_ub=bb,bounds=[(None,None)]*3+[(None,1)],method='highs')
    if r.status!=0: return None
    return r.x
def lp_min(cons,obj):
    A=[];bb=[]
    for v,st in cons:
        A.append(list(v[:3])); bb.append(-v[3])
    r=linprog(c=obj[:3],A_ub=A,b_ub=bb,bounds=[(None,None)]*3,method='highs')
    if r.status!=0: return None
    return r.fun+obj[3], r.x
def feasible(cons):
    x=lp_slack(cons)
    return x is not None and x[3]>1e-9, x
def rng(cons,expr):
    lo=lp_min(cons,expr); hi=lp_min(cons,-expr)
    return lo[0], -hi[0]
stats=collections.Counter()
ret_best={}   # key -> (ratio, witness x, word)
land_best={}
def status_options(cons,num,y,z):
    # R*z = num*z/y ; return list of (kind, lap, constraints)
    # bound num*z - t*y via ranges of z,y separately (coarse)
    zl,zh=rng(cons,RD[z]); yl,yh=rng(cons,RD[y])
    lo=num*zl/yh; hi=num*zh/yl
    opts=[]
    for l in range(int(math.floor((lo-1)/5)), int(math.ceil((hi+1)/5))+1):
        if l<0: continue
        # in way: (5l-1)y < num z < (5l+1) y
        c1=(RD[y]*(5*l-1)-RD[z]*num,True); c2=(RD[z]*num-RD[y]*(5*l+1),True)
        opts.append(('w',l,[c1,c2]))
        # clear: (5l+1) y <= num z <= (5l+4) y
        c3=(RD[y]*(5*l+1)-RD[z]*num,False); c4=(RD[z]*num-RD[y]*(5*l+4),False)
        opts.append(('c',l,[c3,c4]))
    return opts
def record(dic,key,val,x,word):
    if key not in dic or val>dic[key][0]: dic[key]=(val,x,word)
def dfs(cons,num,y,word,seen,last):
    stats['nodes']+=1
    if len(word)>DEPTH: stats['depth']+=1; return
    # enumerate statuses reading by reading
    def rec(z,cons,inway):
        if z==4:
            yield cons,inway; return
        for kind,l,cs in status_options(cons,num,y,z):
            c2=cons+cs
            ok,_=feasible(c2)
            if not ok: continue
            yield from rec(z+1,c2,inway+([(z,l)] if kind=='w' else []))
    for cons2,inway in rec(0,cons,[]):
        if not inway:
            # landing: R = num/y ; sup = num/min y
            m=lp_min(cons2,RD[y])
            record(land_best,"".join(f"{NAMES[a]}{k}" for a,k in word),num/m[0],m[1],word)
            stats['leaves']+=1
            continue
        for (x,K) in inway:
            # x is setter: exit (5K+1)/x >= (5l+1)/z for others (strict for genericity)
            cs=[]
            for (z,l) in inway:
                if z==x: continue
                cs.append((RD[x]*(5*l+1)-RD[z]*(5*K+1),True))
            c3=cons2+cs
            ok,_=feasible(c3)
            if not ok: continue
            if x==0:
                stats['a_sets']+=1
                record(land_best,"A-SETS:"+"".join(f"{NAMES[a]}{k}" for a,k in word+[(0,K)]),0,_ ,word+[(0,K)])
                continue
            if x in seen:
                s=len(seen); bound=(11/9)*(1.5)**(s-1)
                m=lp_min(c3,RD[y])   # min y_{i-1}  -> max R_{i-1}=num/y
                ratio=num/m[0]/bound
                sep="".join(NAMES[a] for a,_ in word[last[x]+1:])
                record(ret_best,(NAMES[x],s,sep),ratio,m[1],word+[(x,K)])
            dfs(c3,5*K+1,x,word+[(x,K)],seen|{x},{**last,x:len(word)})
dfs(base,1,0,[],frozenset(),{})
print(dict(stats))
print("RETURN classes: (x, s, sep): LP sup ratio")
for k,(r,x,w) in sorted(ret_best.items(),key=lambda kv:-kv[1][0]):
    print(k, round(r,6), "".join(f"{NAMES[a]}{l}" for a,l in w), [round(t,4) for t in x])
print("LANDINGS top 15")
for k,(r,x,w) in sorted(land_best.items(),key=lambda kv:-kv[1][0])[:15]:
    print(k, round(r,6), [round(t,4) for t in x])
print("a sets:", [k for k in land_best if k.startswith("A-SETS")][:20])
