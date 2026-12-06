"""Each (window,i,j) is a separate occurrence, including shared endpoints."""
from pathlib import Path
import csv,json,sys
from math import isqrt
from collections import Counter
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'round22'))
from scan import look,prime,mask
ROOT=Path(__file__).resolve().parent
def constants(n):return [(17,5,13),(37,10,27),(17,5,20),(17,5,20),(37,10,27)][n%5]
def scores(n,m):
    x=np.arange(6,n-17);return look[16*m[x]+m[2*n-18-x],0]
def smallmask(z):
    good=np.arange(len(prime))>=2
    for p in range(2,z+1):
        if prime[p]:good[2*p::p]=False
    return sum(good[6*i:len(good)-18+6*i].astype(int)<<i for i in range(4))
def factors(n,x,L,z):
    qs=[q for q in range(2,isqrt(2*n)+1) if prime[q]]
    F={}
    def divisors(h):
        if h not in F:F[h]={q for q in qs if h!=q and h%q==0}
        return F[h]
    first=Counter();raw=Counter();S=D=corrected=0
    for k in range(L):
        for i in range(4):
            for j in range(4):
                if not 1<=i+j<=5:continue
                p=x+6*(k+i);t=2*n-18-x+6*(j-k)
                div=divisors(p)|divisors(t)
                if div and min(div)<=z:continue
                D+=1
                if not div:S+=1;continue
                first[min(div)]+=1;raw.update(div)
                corrected+=1 if min(div)<=31 else len(div)
    assert D-S==sum(first.values()) and corrected>=D-S
    return D,S,first,raw,corrected
def dump(file,rows):
    with (ROOT/file).open('w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
def calibration():
    rows=[]
    for n in (2014,2284):
        a,b,C=constants(n);s=scores(n,mask)
        # Exhaust every legal end for each start, keep every truly certifying chain.
        for i in range(len(s)):
            ps=np.cumsum(s[i::6]);Ls=np.arange(1,len(ps)+1)
            for k in np.flatnonzero(b*ps-a*Ls>C):
                L=int(k+1);S=int(ps[k]);x=i+6
                for z in (5,7,11,13,17):
                    D,ss,first,raw,corr=factors(n,x,L,z);assert ss==S
                    threshold=(a*L+C)//b+1
                    rows.append(dict(n=n,x=x,L=L,z=z,D=D,S=S,required=threshold,margin=S-threshold,loss=D-S,raw=sum(raw.values()),corrected=corr,first=json.dumps(first,sort_keys=True),by_q=json.dumps(raw,sort_keys=True)))
    dump('calibration.csv',rows)
    for n in (2014,2284):
        rr=[r for r in rows if r['n']==n and r['z']==17];best=max(rr,key=lambda r:constants(n)[1]*r['S']-constants(n)[0]*r['L'])
        print(n,len(rr),best)
def choose(n,m):
    s=scores(n,m);a,b,C=constants(n);best=None
    # Predetermined menu: lengths 1..4, maximize scaled margin, ties shortest then leftmost.
    for L in range(1,5):
        k=len(s)-6*(L-1)
        totals=sum(s[6*i:6*i+k] for i in range(L))
        idx=int(np.argmax(totals));key=(b*int(totals[idx])-a*L-C,-L,-idx)
        if best is None or key>best:best=key
    return 6-best[2],-best[1]
if __name__=='__main__':calibration()
