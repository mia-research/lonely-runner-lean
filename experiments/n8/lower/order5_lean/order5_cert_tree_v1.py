# Exact polytope decision tree for order-five certificates (reciprocal coords x=1/b, y=1/c, z=1/d).
# Halfspace: (a,b,c,r) meaning a*x+b*y+c*z <= r, all Fractions.
from fractions import Fraction as F
import itertools, math, sys, json
T = F(399,100)
def ev(h,p): return h[0]*p[0]+h[1]*p[1]+h[2]*p[2]-h[3]
def solve3(h1,h2,h3):
    A=[[h1[0],h1[1],h1[2],h1[3]],[h2[0],h2[1],h2[2],h2[3]],[h3[0],h3[1],h3[2],h3[3]]]
    n=3
    for col in range(n):
        piv=None
        for r in range(col,n):
            if A[r][col]!=0: piv=r;break
        if piv is None: return None
        A[col],A[piv]=A[piv],A[col]
        for r in range(n):
            if r!=col and A[r][col]!=0:
                f=A[r][col]/A[col][col]
                A[r]=[A[r][i]-f*A[col][i] for i in range(4)]
    return tuple(A[i][3]/A[i][i] for i in range(n))
def verts_brute(H):
    V={}
    for i,j,k in itertools.combinations(range(len(H)),3):
        p=solve3(H[i],H[j],H[k])
        if p is None: continue
        if all(ev(h,p)<=0 for h in H):
            V.setdefault(p,set()).update(t for t in range(len(H)) if ev(H[t],p)==0)
    return V
def clip(H,V,h):
    # V: dict point->tightset (indices into H). returns new H,V for H+[h]
    idx=len(H); H2=H+[h]
    s={p:ev(h,p) for p in V}
    NV={}
    for p,t in V.items():
        if s[p]<=0:
            NV[p]=set(t)|({idx} if s[p]==0 else set())
    pts=list(V.items())
    for (p,tp),(q,tq) in itertools.combinations(pts,2):
        if (s[p]<0 and s[q]>0) or (s[p]>0 and s[q]<0):
            common=tp&tq
            if len(common)>=2:
                lam=s[p]/(s[p]-s[q])
                r=tuple(p[i]+lam*(q[i]-p[i]) for i in range(3))
                NV.setdefault(r,set()).update(common|{idx})
    # prune non-vertices (fewer than 3 tight)
    NV={p:t for p,t in NV.items() if len(t)>=3}
    return H2,NV
def lowers_uppers_pair(j,k):
    L=[(F(0),F(0),F(0),F(1)),(F(5*j+1),F(0),F(0),F(0)),(F(0),F(5*k+1),F(0),F(0))]
    U=[(F(0),F(0),F(0),F(4)),(F(5*j+4),F(0),F(0),F(0)),(F(0),F(5*k+4),F(0),F(0))]
    return L,U
# linear form represented as (cx,cy,cz,const): value = cx*x+cy*y+cz*z+const
def cell_pair(j,k):
    L,U=lowers_uppers_pair(j,k)
    out=[]
    for a in L:
        for u in U:
            # a + 2z <= u  ->  (a-u) + 2z <= 0 -> halfspace (ax-ux, ay-uy, az-uz+2) <= uconst - aconst
            out.append((a[0]-u[0],a[1]-u[1],a[2]-u[2]+2,u[3]-a[3]))
    return out
def cell4(j,k,l):
    L=[(F(0),F(0),F(0),F(1)),(F(5*j+1),F(0),F(0),F(0)),(F(0),F(5*k+1),F(0),F(0)),(F(0),F(0),F(5*l+1),F(0))]
    U=[(F(0),F(0),F(0),T),(F(5*j+4),F(0),F(0),F(0)),(F(0),F(5*k+4),F(0),F(0)),(F(0),F(0),F(5*l+4),F(0))]
    out=[]
    for a in L:
        for u in U:
            out.append((a[0]-u[0],a[1]-u[1],a[2]-u[2],u[3]-a[3]))
    return out
def bands(v,lo=F(1),hi=F(4)):
    # lap indices j with band [(5j+1)/v,(5j+4)/v] meeting [lo,hi] (v>0 speed)
    if v<=0: return []
    j0=math.floor((v*lo-4)/5); j1=math.ceil((v*hi-1)/5)
    return [j for j in range(j0,j1+1) if (5*j+4)>=v*lo and (5*j+1)<=v*hi]
def candidates(p):
    x,y,z=p
    b=1/x; c=1/y
    cs=[]
    for j in bands(b):
        for k in bands(c):
            C=cell_pair(j,k)
            if all(ev(h,p)<=0 for h in C): cs.append((('P',j,k),C))
    if z>0:
        d=1/z
        for j in bands(b):
            for k in bands(c):
                for l in bands(d):
                    C=cell4(j,k,l)
                    if all(ev(h,p)<=0 for h in C): cs.append((('Q',j,k,l),C))
    return cs
stats={'leaf':0,'split':0,'nocell':0,'leafP':0,'leafQ':0,'maxdepth':0}
def build(H,V,depth):
    stats['maxdepth']=max(stats['maxdepth'],depth)
    pts=list(V)
    cen=tuple(sum(p[i] for p in pts)/len(pts) for i in range(3))
    cs=candidates(cen)
    if not cs:
        stats['nocell']+=1
        return ('NOCELL',cen)
    # prefer a cell containing all vertices
    best=None
    for name,C in cs:
        viol=[h for h in C if any(ev(h,p)>0 for p in pts)]
        if not viol:
            stats['leaf']+=1; stats['leaf'+name[0]]+=1
            return ('LEAF',name)
        sc=(len(viol), 0 if name[0]=='P' else 1)
        if best is None or sc<best[0]: best=(sc,name,viol)
    _,name,viol=best
    # choose violated facet that splits most evenly
    def bal(h):
        s=[ev(h,p) for p in pts]; return -min(sum(1 for t in s if t<0),sum(1 for t in s if t>0))
    h=min(viol,key=bal)
    neg=(-h[0],-h[1],-h[2],-h[3])
    stats['split']+=1
    H1,V1=clip(H,V,h); H2,V2=clip(H,V,neg)
    return ('SPLIT',h,build(H1,V1,depth+1),build(H2,V2,depth+1))
def run(H0,label):
    V=verts_brute(H0)
    t=build(H0,V,0)
    return t
if __name__=="__main__":
    B=F(sys.argv[1])
    sys.setrecursionlimit(100000)
    one=F(1);z0=F(0)
    # domain A: 1/B<=x<=1, y<=x<=2y, 0<=z<=y
    HA=[(one,z0,z0,one),(-B,z0,z0,-one),(-one,one,z0,z0),(one,-2*one,z0,z0),(z0,z0,-one,z0),(z0,-one,one,z0)]
    tA=run(HA,'A')
    print('A',B,stats)
