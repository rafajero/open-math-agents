"""R41–48. Scalar wheel reflection, with an independent primality oracle."""
import json
from math import isqrt
from pathlib import Path
import numpy as np
OUT=Path(__file__).parent
def sieve(n):
    p=np.ones(n+1,dtype=bool);p[:2]=False
    for s in range(2,isqrt(n)+1):
        if p[s]:p[s*s::s]=False
    return p
def run():
    P=sieve(2000050);ts=np.arange(630,2000001,30)
    levels=['square','next_product','next_square','cube']
    totals={l:0 for l in levels};total_false=0;first_bad=None;byk={};edge=[]
    for k in (7,11,13,17,19):
        ts0=ts.copy()
        for r in np.flatnonzero(P[:k]):ts0=ts0[ts0%r==0]
        ts0=ts0[ts0%k!=0];ell=int(np.flatnonzero(P[k+1:2*k+1])[0])+k+1
        byk[k]={}
        wins={l:np.zeros(len(ts0),dtype=bool) for l in levels}
        for T in ts0[:1]:
            for x in range(2,k**3):
                if any(x%r==0 for r in np.flatnonzero(P[:k])):continue
                factors=[r for r in range(k,isqrt(x)+1) if P[r] and x%r==0 and P[x//r]]
                assert bool(factors)==(not P[x])
                if x<k*ell:assert (not P[x])==(x==k*k)
        for d in (6,12):
            for x in range(2,k**3-d):
                q=ts0-x-d; eligible=(x+d<=q)&(q>k)
                act=eligible&P[q]&P[q+d]
                if not any(act):continue
                if not (P[x] and P[x+d]):
                    if x+d<k*ell:
                        assert k*k in (x,x+d)
                        total_false+=int(act.sum())
                        if first_bad is None:first_bad=[int(ts0[act][0]),d,x,k]
                    continue
                for l,b in zip(levels,(k*k,k*ell,ell*ell,k**3)):
                    if x+d<b:wins[l]|=act
        for l in levels:
            c=int(wins[l].sum());totals[l]+=c;byk[k][l]=c
        byk[k]['targets']=len(ts0)
        for j in range(1,len(levels)):
            new=wins[levels[j]]&~wins[levels[j-1]]
            if any(new):edge.append([k,levels[j],int(ts0[new][0])])
    print(json.dumps(dict(total=len(ts),certified=totals,by_k=byk,
                         false_pairs_without_square_exclusion=total_false,one_false=first_bad,first_gains=edge)))
if __name__=='__main__':run()
