import sys, random
from fractions import Fraction as F
sys.setrecursionlimit(100000)
import order5_cert_tree_v1 as T
def descend(t,p):
    while t[0]=='SPLIT':
        _,h,a,b=t
        t = a if T.ev(h,p)<=0 else b
    return t
def clear(v,R):
    s=(v*R)%5
    return 1<=s<=4
B=F(sys.argv[1]); N=int(sys.argv[2])
one=F(1);z0=F(0)
HA=[(one,z0,z0,one),(-B,z0,z0,-one),(-one,one,z0,z0),(one,-2*one,z0,z0),(z0,z0,-one,z0),(z0,-one,one,z0)]
t=T.run(HA,'A')
random.seed(1)
bad=0
for i in range(N):
    while True:
        x=F(random.randint(1,10**6),10**6); y=F(random.randint(1,10**6),10**6); z=F(random.randint(1,10**6),10**6)
        p=(x,y,z)
        if all(T.ev(h,p)<=0 for h in HA) and z>0: break
    lf=descend(t,p)
    assert lf[0]=='LEAF'
    name=lf[1]
    C=T.cell_pair(*name[1:]) if name[0]=='P' else T.cell4(*name[1:])
    if not all(T.ev(h,p)<=0 for h in C): bad+=1; print('NOT IN CELL',p,name); continue
    # independent: produce R and check clearness exactly
    b,c,d=1/x,1/y,1/z
    if name[0]=='Q':
        j,k,l=name[1:]
        R=max(F(1),(5*j+1)*x,(5*k+1)*y,(5*l+1)*z)
        ok=R<4 and all(clear(v,R) for v in (F(1),b,c,d))
    else:
        j,k=name[1:]
        u=max(F(1),(5*j+1)*x,(5*k+1)*y); v=min(F(4),(5*j+4)*x,(5*k+4)*y)
        # search d-clear point in [u,v): left end of a d band or u
        ok=False
        cand=[u]+[F(5*m+1,1)*z for m in range(int(d*u)//5-1,int(d*v)//5+2)]
        for R in cand:
            if u<=R<v and R<4 and all(clear(w,R) for w in (F(1),b,c,d)): ok=True;break
    if not ok: bad+=1; print('NO CLEAR',p,name)
print('samples',N,'bad',bad)
