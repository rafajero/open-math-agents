"""All separated starts x=2,...,n-18. Report gains by starting base."""
import csv
from itertools import product
from math import isqrt
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
def frontier():
    with (ROOT.parent/'round19/frontiers.csv').open() as f:
        return [tuple(int(r[k]) for k in 'abcde') for r in csv.DictReader(f) if r['test']=='center_or_mixed' and r['frontier']=='min_trigger']
triggers=frontier()
def profile(u,v):
    return [sum(bool(u>>i&1 and v>>j&1) for i,j in product(range(4),repeat=2) if i+j==h+1) for h in range(5)]
def passes(u,v):
    p=profile(u,v)
    return any(all(a>=b for a,b in zip(p,t)) for t in triggers)
look=np.array([(sum(profile(u,v)),passes(u,v)) for u,v in product(range(16),repeat=2)])
prime=np.ones(22010,dtype=bool);prime[:2]=False
for d in range(2,isqrt(len(prime)-1)+1):
    if prime[d]:prime[d*d::d]=False
mask=sum(prime[6*i:len(prime)-18+6*i].astype(int)<<i for i in range(4))
def chains(delta,C):
    # Exists end>=start with prefix[end+1]-prefix[start]>C.
    ans=np.zeros(len(delta),bool)
    for k in range(6):
        ps=np.r_[0,np.cumsum(delta[k::6])]
        ans[k::6]=np.maximum.accumulate(ps[:0:-1])[::-1]-ps[:-1]>C
    return ans
def scan(n):
    x=np.arange(2,n-17);y=2*n-18-x
    s,old=look[16*mask[x]+mask[y]].T;old=old.astype(bool)
    pair=np.zeros(len(s),bool);pair[:-6]=(s[:-6]>=5)&(s[6:]>=5)
    tri=np.zeros(len(s),bool);l,m,r=s[:-12],s[6:-6],s[12:]
    tri[:-12]=((l==0)&(m==2)&(r==4))|((l==4)&(m==2)&(r==0))|((l>=5)&(r>=6))|((l>=6)&(r>=5))|((l>=5)&(m>=4)&(r>=5))
    chain=chains(3*s-14,4)
    a,b,C=[(17,5,13),(37,10,27),(17,5,20),(17,5,20),(37,10,27)][n%5]
    mod=(x>=6)&chains(b*s-a,C)
    tests=[pair,tri,chain,mod]
    return [n,sum(old),*[int(np.sum(z)) for z in tests],*[int(np.sum(z&~old)) for z in tests]]
if __name__=='__main__':
    rows=[scan(n) for n in range(301,11001)]
    with (ROOT/'scan.csv').open('w') as f:
        wr=csv.writer(f);wr.writerow('n old pair triple chain modchain pair_extra triple_extra chain_extra modchain_extra'.split());wr.writerows(rows)
    for n in (2014,2284):print(rows[n-301])
    a=np.array(rows);print('coverage',np.sum(a[:,1:]>0,axis=0),'totals',a[:,1:].sum(axis=0))
