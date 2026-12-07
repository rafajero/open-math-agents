"""Full homogeneous census and a test of the 20 R2750 sign phases."""
import csv
from itertools import product
from math import isqrt
from pathlib import Path
D=Path(__file__).parent
N=20000
spf=list(range(2*N+13))
for d in range(2,isqrt(len(spf)-1)+1):
    if spf[d]==d:
        for v in range(d*d,len(spf),d):
            if spf[v]==v:spf[v]=d
def prime(v):return v>=2 and spf[v]==v
def near(v,g):return prime(v-g) or prime(v+g)
def save(name,head,rows):
    with (D/(name+'.csv')).open('w') as f:
        w=csv.writer(f);w.writerow(head.split());w.writerows(rows)
signs=list(product((-6,6),(-6,6),(-12,12),(-12,12)))
def compatible(n,d,ss):
    a,b,c,e=ss
    return all(any(all(v%r for v in (p,p+a,p+d,p+d+b,2*n-p-d,2*n-p-d+c,2*n-p,2*n-p+e)) for p in range(r)) for r in (3,5,7))
with (D.parent/'round2750/phases.csv').open() as f:
    hard={(int(r['d_mod105']),int(r['n_mod105'])) for r in csv.DictReader(f) if r['admissible_signs']=='1'}
assert len(hard)==20
sg={}
for d,n in hard:
    t=[s for s in signs if compatible(n,d,s)];assert len(t)==1;sg[d,n]=t[0]
def homogeneous(n,g):
    for b in endpoints[g]:
        if b>n:break
        c=2*n-b
        if prime(c) and near(c,g):return b
    return 0
endpoints={g:[b for b in range(2,N+1) if prime(b) and near(b,g)] for g in (6,12)}
census=[];found={};first=None
for n in range(301,N+1):
    h6=homogeneous(n,6);h12=homogeneous(n,12)
    census.append((n,h6,h12))
    if all(key in found for key in hard if key[1]==n%105):continue
    bad=[]
    for p in range(max(19,(n+1)//2),3*n//2+1):
        q=2*n-p
        if prime(q) and prime(p) and near(q,12) and not near(q,6) and not near(p,12) and not near(p,6):
            bad.append(p)
            if first is None:first=(n,q,p)
    for i,p in enumerate(bad):
        for pp in bad[i+1:]:
            d=pp-p;key=(d%105,n%105)
            if d<=24 or key not in hard or key in found:continue
            a,b,c,e=sg[key];q=2*n-pp
            if prime(q+c) and prime(q+d+e) and all(x%r for x in (p,p+a,pp,pp+b,q,q+c,q+d,q+d+e) for r in (3,5,7)):
                found[key]=(*key,n,d,p,pp,q,q+d,a,b,c,e,*[spf[v] for v in (p-6,p+6,pp-6,pp+6)])
assert set(found)==hard
save('phases','dm nm n d p pp q qq s1 s2 s3 s4 fac1 fac2 fac3 fac4',sorted(found.values()))
save('census','n gap6_anchor gap12_anchor',census)
print('first',first,'phases',len(found),'example',min(found.values(),key=lambda x:x[2]),'max n',max(x[2] for x in found.values()),'exceptional',[n for n,a,b in census if not a and not b])
# Enumerate every locally eligible ordered pair with b in the full Goldbach range.
# Count the cases where every eligible center at one target misses both 6-neighbors.
batch=[]
allb=[b for b in range(2,2*N) if prime(b) and near(b,12) and not near(b,6)]
for n in range(301,1501):
    eligible=[]
    for b in allb:
        c=2*n-b
        if c<2:break
        if prime(c) and not near(c,12):eligible.append((b,c,int(near(c,6))))
    batch.append((n,len(eligible),sum(t[2] for t in eligible)))
    if len(eligible)>=2 and not any(t[2] for t in eligible) and not any(x[1]>=2 and x[2]==0 for x in batch[:-1]):
        print('all fail',n,eligible)
save('anchors','n eligible hits',batch)
print('full-anchor targets',sum(k>=2 and h==0 for n,k,h in batch), 'all with hits',sum(h>0 for n,k,h in batch))
