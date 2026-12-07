from pathlib import Path
from math import isqrt
from itertools import combinations
from collections import Counter
import csv,sys
import numpy as np
D=Path(__file__).parent
def save(name,head,rows):
    with (D/(name+'.csv')).open('w') as f:
        w=csv.writer(f);w.writerow(head.split());w.writerows(rows)
N=156550
x=np.arange(2*N+25);P=x>=2;spf=x.copy()
for d in range(2,isqrt(len(x))+1):
    if P[d]:
        P[d*d::d]=False
        t=spf[d*d::d];np.minimum(t,d,out=t)
def near(g):return np.roll(P,g)|np.roll(P,-g)
h6,h12=near(6),near(12)
right=np.flatnonzero(P&h12)
def domain(n):
    q=right[right.searchsorted((n+1)//2):right.searchsorted(3*n//2,'right')]
    return q,2*n-q
def rough(y,z):return (spf[y]>z)|(spf[y]==y)
primes=np.flatnonzero(P[:isqrt(3*N//2)+1])
def calibration(z):
    n=115117;q,y=domain(n);rows=[];pairs=Counter()
    for b,p in zip(q[rough(y,z)],y[rough(y,z)]):
        ds=[int(d) for d in primes if z<d and d*d<=p and p%d==0]
        rows.append((b,p,len(ds),' '.join(map(str,ds))))
        pairs.update(combinations(ds,2))
    parent={}
    def root(x):
        while x in parent:x=parent[x]
        return x
    edges=[]
    for (a,b),v in sorted(pairs.items(),key=lambda t:(-t[1],t[0])):
        if root(a)!=root(b):parent[root(a)]=root(b);edges.append((a,b,v))
    save('centers'+str(z),'b p multiplicity factors',rows)
    save('pairs'+str(z),'a b weight accepted',[(a,b,v,int((a,b,v) in edges)) for (a,b),v in sorted(pairs.items())])
    print('focus',z,len(rows),sum(r[2] for r in rows),Counter(r[2] for r in rows),len(pairs),len(edges),sum(v for a,b,v in edges),edges[:6],flush=True)
    return edges
weights={}; forests={}
for z in (13,23):
    edge=calibration(z);w=np.ones(3*N//2+1,dtype=np.int16)
    for d in primes:
        if d>z:w[d*d::d]-=1
    wf=w.copy()
    for a,b,_ in edge:
        step=a*b;first=((b*b+step-1)//step)*step;wf[first::step]+=1
    for d in primes:
        if d<=z:w[d*2::d]=0;wf[d*2::d]=0
    weights[z]=w;forests[z]=wf
def cap(live,step):
    chosen=set()
    for b in live:
        if b-step not in chosen:chosen.add(b)
    return len(chosen)
def pack(live):
    last={};k=0
    for b in live:
        if b-last.get(b%6,-100)>=18:last[b%6]=b;k+=1
    return k
def critical(b,s):
    a=c=b
    while a-12 in s:a-=12
    while c+12 in s:c+=12
    return (b-a)%24==0 and (c-b)%24==0
def run(n):
    anchor,center=domain(n); mask=rough(center,23);q=anchor[mask];p=center[mask]
    qlist=q.tolist();s=set(qlist);C=cap(qlist,12);chosen=np.arange(len(q))%4!=3
    k=int(P[p[chosen]].sum());limit=max(64,3*(C-k+1));cost=0
    for y in p[~chosen]:
        if k>C or cost>=limit:break
        cost+=1;k+=int(P[y])
    deferred=[]
    for phase in (1,2):
        for b in (qlist if phase==1 else deferred):
            if k>C or cost>=limit:break
            g=critical(b,s)
            if phase==1 and not g:deferred.append(b);continue
            for y in (2*n-b-6,2*n-b+6):
                if cost>=limit:break
                if rough(y,13):
                    cost+=1
                    if P[y]:s.remove(b);C-=int(g);break
        if phase==1:pass1=int(k>C)
    live=np.array(sorted(s));y=2*n-live
    allow6=~(h6[live]&h6[y]);allow12=~h12[y]
    j6=cap(live[allow6].tolist(),6);j12=cap(live[allow12].tolist(),12)
    both=allow6&allow12;j=pack(live[both].tolist());j37=pack(live[both&rough(y,37)].tolist())
    B,F=(int(weights[z][center].sum()) for z in (13,23))
    A,G=(int(forests[z][center].sum()) for z in (13,23))
    c37=cap(live[rough(y,37)].tolist(),12) if k<=C else C
    comps=[]; Q=set(qlist)
    for a in qlist:
        if a-12 in Q:continue
        bs=[a]
        while bs[-1]+12 in Q:bs.append(bs[-1]+12)
        yy=[2*n-b for b in bs]
        j=cap([b for b,y0 in zip(bs,yy) if b in s and not h12[y0]],12)
        v=sum(int(weights[23][t]) for t in yy)-j
        f=sum(int(forests[23][t]) for t in yy)-j
        comps.append((len(bs),v,f))
        if n in (115117,128972) and len(sys.argv)==1:
            detail.append((n,a,len(bs),j,v,f,' '.join(map(str,yy))))
    assert sum(v for _,v,f in comps)==F-j12 and sum(f for _,v,f in comps)==G-j12
    vals=[]
    for i in (1,2):
        vals.extend([sum(max(0,t[i]) for t in comps if t[0]==1),sum(max(0,-t[i]) for t in comps),sum(max(0,t[i]) for t in comps),sum(t[0]==2 and t[i]>0 for t in comps)])
    return (n,F,G,j12,*vals,pass1,int(k>C),int(k>c37))
detail=[]
header='n B23 F23 J12 Sraw Draw Praw pairsraw Sforest Dforest Pforest pairsforest pass1 pass2 cut37'
if __name__=='__main__':
    if len(sys.argv)==1:
        save('focus',header,[run(n) for n in (115117,128972)])
        save('components','n first length J12 raw forest centers',detail)
    else:save('fresh',header,(run(n) for n in range(136551,156551)))
