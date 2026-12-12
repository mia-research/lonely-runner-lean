# float exploration only: longest (1,b,c)-clear closed component in [1,4], times c
import math, sys
def comps(xs, lo=1.0, hi=4.0):
    # clear set of readings xs in [lo,hi]: intersection of bands [(5j+1)/x,(5j+4)/x]
    ivs=[(lo,hi)]
    for x in xs:
        bands=[]
        j0=math.floor((x*lo-4)/5); j1=math.ceil((x*hi-1)/5)
        for j in range(j0,j1+1):
            bands.append(((5*j+1)/x,(5*j+4)/x))
        new=[]
        for (a,b) in ivs:
            for (p,q) in bands:
                u=max(a,p); v=min(b,q)
                if u<=v: new.append((u,v))
        ivs=new
    return ivs
def width(xs):
    iv=comps(xs); return max((v-u for u,v in iv), default=-1)
mode=sys.argv[1]
if mode=="pair":
    # scan r=c/b in [1,2], b large; report min of width*c
    for b in [13,20,30,44,60,100,200]:
        worst=(9,None)
        n=4000
        for i in range(n+1):
            r=1+i/n
            c=r*b
            w=width([b,c])*c
            if w<worst[0]: worst=(w,r)
        print(b,worst)
