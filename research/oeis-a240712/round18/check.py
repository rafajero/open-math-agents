"""Run with python round18/check.py /tmp/weights16.bin (from round16/moments.cpp)."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from collections import Counter,defaultdict
import csv,sys
import numpy as np
root=Path(__file__).resolve().parent
def save(name,header,rows):
    with (root/name).open('w',newline='') as f:
        out=csv.writer(f);out.writerow(header);out.writerows(rows)
with redirect_stdout(StringIO()):
    data=run_path(str(root.parent/'round2/verify.py'))
prime=data['prime']
def admissible(p):
    return p>=2 and all(p==q or p%q for q in (2,3,5,7,11))
def greedy(bits,step):
    if step==2:
        return greedy(bits[::2],1)+greedy(bits[1::2],1)
    last=-10;count=0
    for i,hit in enumerate(bits):
        if hit and i-last>step:
            last=i;count+=1
    return count
# modes: 1 forbids distance 6, 2 forbids only 12, 3 forbids both.
def bound(bits,mode):
    if mode!=3:return greedy(bits,mode)
    i=k=0
    while i<len(bits):
        if bits[i]:k+=1;i+=3
        else:i+=1
    return k
rows=[]
for n in (391,484):
    for h in (-6,-3,0,3,6):
        m=n+h
        mode=3 if h==0 else 1 if abs(h)==3 else 2
        best=None
        for L in range(1,(m-2)//6+2):
            raw=bound([True]*L,mode)
            for a in range(2,m-6*(L-1)+1):
                ps=range(a,a+6*L,6)
                k=sum(bool(prime[p] and prime[2*m-p]) for p in ps)
                if k>raw:continue
                cap=bound([admissible(p) and admissible(2*m-p) for p in ps],mode)
                if k>cap:
                    best=(L,a,k,cap,raw);break
            if best:break
        rows.append((n,h,mode,*(best or ('','','','',''))))
print('windows',rows,flush=True)
save('windows.csv',['n','offset_m','mode','shortest_length','first_start','partitions','screened_cap','unscreened_cap'],rows)
# six positions w+6i, i=0..5. The mixed branches use i=3-j.
def slot_masks(adj):
    return [mask for mask in range(64) if all(not(mask>>i&1 and mask>>(i+2)&1) for i in range(4))
            and all(not(mask>>i&1 and mask>>(i+1)&1) for i in adj)]
print('slot masks',len(slot_masks([])),slot_masks([1,2,3]),flush=True)
# Moments; each nonempty group guarantees ceil(sum^2/sum_of_squares) hits.
with (root.parent/'round15/diagonal.csv').open() as f:
    blocked={int(r['residue_mod_2310']) for r in csv.DictReader(f) if int(r['viable_of_27'])==0}
weights=np.fromfile(sys.argv[1],dtype=np.int32).reshape(-1,3).sum(axis=1)
def cells(X,M):
    groups=defaultdict(lambda:[0,0,0])
    for n in range(X+1,2*X+1):
        if n%2310 not in blocked:continue
        v=int(weights[n]);g=groups[n%M];g[0]+=1;g[1]+=v;g[2]+=v*v
    return {r:(k,k-(s*s+q-1)//q if q else k) for r,(k,s,q) in groups.items()}
rows=[]
for X in (500000,250000):
    a=cells(X,2310);b=cells(X,2310*13)
    ranked=sorted(a,key=lambda r:(-a[r][1],r))
    for r in ranked:
        children=[b.get(r+2310*k,(0,0)) for k in range(13)]
        rows.append((X,r,*a[r],sum(v for _,v in children),min(k for k,_ in children),max(k for k,_ in children)))
    print('moments',X,sum(v for k,v in a.values()),sum(v for k,v in b.values()),[(r,a[r][1]) for r in ranked[:10]],'top10',sum(a[r][1] for r in ranked[:10]),'groups',len(b),min(k for k,v in b.values()),max(k for k,v in b.values()),flush=True)
save('moments.csv',['X','residue','size','old_bound','bound_split_13','min_child_size','max_child_size'],rows)
miss={n for n in range(5,1000001) if not data['ws'][6][n]}
for d in (3,6):
    pairs=sorted(n for n in miss if n+d in miss)
    print('pair starts',d,pairs,'represent at least one tail n',[(n,n+d) for n in pairs if (n+3 if d==6 else n+3)>300],flush=True)
print('tail double misses',[(n,[n+h for h in (-3,0,3) if n+h in miss]) for n in sorted({m+h for m in miss for h in (-3,0,3) if 300<m+h<=1000000}) if sum(n+h in miss for h in (-3,0,3))>=2],flush=True)
# Look for the first actual rectangle beating the coupled capacity on the requested targets.
for n in (391,484):
    best=0;witness=None
    for x in range(2,n):
        y=2*n-18-x
        if x+18>y:break
        rows4=[[(x+6*i,y+6*j) for i in range(4) for j in range(4) if i+j==3+h and prime[x+6*i] and prime[y+6*j]] for h in range(-2,3)]
        val=sum(map(len,rows4))
        if val>best:best=val;witness=(x,y,[len(r) for r in rows4])
    print('strongest rectangle',n,best,witness)
# Separate the two-miss triples of small indices into actual branches.
for n in sorted({m+h for m in miss for h in (-3,0,3) if 8<=m+h<=300}):
    triple=[bool(data['ws'][6][n+h]) for h in (-3,0,3)]
    if triple.count(False)>=2:
        print('small double',n,triple,'covered12',any(data['ws'][12][max(0,n+h)] for h in (-6,0,6)),'mixed',int(np.fromfile(sys.argv[1],dtype=np.int32,count=3,offset=12*n)[2]>0))
# Control with the same number of groups, using contiguous pieces of each class.
for X in (500000,250000):
    loss=0
    for r in blocked:
        first=X+1+(r-X-1)%2310
        vals=weights[first:2*X+1:2310]
        for block in np.array_split(vals,13):
            k=len(block);s=sum(map(int,block));q=sum(int(v)**2 for v in block)
            loss+=k-(s*s+q-1)//q if q else k
    print('equal-size contiguous control',X,loss)
