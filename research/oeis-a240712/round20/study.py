"""Run from any working directory; R19 profile table is the only data input."""
import csv,itertools
from collections import Counter,defaultdict
from pathlib import Path
from math import isqrt
import numpy as np
root=Path(__file__).parent
def bits(u,k):return {i for i in range(k) if u>>i&1}
def rows(a,b,k):
    return [set(i for i in a if h+k-3-i in b) for h in range(5)]
def profile(r):return tuple(map(len,r))
def centers(r,d):return any(i+d in R for h,R in enumerate(r) if (h==2 or abs(h-2)==d) for i in R)
def repair(a,b,k):
    return any(k-1-i in b and any(i+d in a for d in (-2,-1,1,2))
               and any(k-1-i+e in b for e in (-2,-1,1,2)) for i in a)
def mixed(a,b,k):
    return any(k-1-i in b and any(i+d in a and k-1-i+e in b for d,e in itertools.product((-2,-1,1,2),repeat=2) if abs(d)!=abs(e)) for i in a)
def le(a,b):return all(x<=y for x,y in zip(a,b))
def save(name,heads,rows):
    with (root/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(heads);w.writerows(rows)
configs=[]
for u,v in itertools.product(range(16),repeat=2):
    a,b=bits(u,4),bits(v,4);r=rows(a,b,4)
    configs.append((profile(r),centers(r,1),centers(r,2),mixed(a,b,4)))
with (root.parent/'round19/frontiers.csv').open() as f:
    triggers=[tuple(int(r[c]) for c in 'abcde') for r in csv.DictReader(f) if r['test']=='center_or_mixed' and r['frontier']=='min_trigger']
ok=[any(le(t,p) for t in triggers) for p,*_ in configs]
P=np.ones(20020,dtype=bool);P[:2]=False
for d in range(2,isqrt(len(P)-1)+1):
    if P[d]:P[d*d::d]=False
mask=sum(P[6*i:len(P)-18+6*i].astype(int)<<i for i in range(4))
lut=np.array(ok);data=[]
for n in range(2001,10001):
    x=np.arange(2,n-17);good=x[lut[16*mask[x]+mask[2*n-18-x]]]
    data.append((n,len(good),int(good[0]) if len(good) else 0))
save('scan.csv',['n','passing_bases','first_x'],data)
low=min(k for n,k,x in data);print('scan',low,[r for r in data if r[1]==low], 'failures',sum(k==0 for n,k,x in data))
# Six slots. Outer bits are indexed 0 and 5; core bits occupy 1..4.
for u,v in [(9,15),(15,9)]:
    out=[]
    for f in range(16):
        a=bits(2*u+(f&1)+32*((f>>1)&1),6);b=bits(2*v+((f>>2)&1)+32*((f>>3)&1),6)
        if repair(a,b,6):out.append(f)
    print('edge',u,v,out)
# Joint pair of exact profiles. A is x..x+24, B is y-6..y+18.
blocks=defaultdict(set)
for u,v in itertools.product(range(32),repeat=2):
    a,b=bits(u,5),bits(v,5)
    p=configs[16*(u%16)+(v//2)][0];q=configs[16*(u//2)+(v%16)][0]
    blocks[p,q].add(repair(a,b,5))
bad={p for p,c,d,m in configs if not(c or d or m)}
badpairs=[k for k,values in blocks.items() if False in values]
new=[(p,q) for (p,q),s in blocks.items() if p in bad and q in bad and s=={True}]
strict=[(p,q) for p,q in new if any(le(p,a) and le(q,b) for a,b in badpairs)==False]
print('coupled exact',len(blocks),len(new),'monotone gain',len(strict))
def rank(k):return (sum(map(sum,k)),k)
for k in sorted(new,key=rank)[:3]:print('example',k)
if strict: print('strict example',min(strict,key=rank))
save('coupled.csv',['left','right','forced_by_lower_bounds'],[(' '.join(map(str,p)),' '.join(map(str,q)),int((p,q) in strict)) for p,q in sorted(new,key=rank)])
# Conditional Pareto frontier: exclude vacuous profiles in the E6 domain.
feas=[(p,d,m) for p,c,d,m in configs if not c]
for name,test in [('12',lambda d,m:d),('mixed',lambda d,m:m),('either',lambda d,m:d or m)]:
    good=[]
    for t in itertools.product(range(3),range(4),range(5),range(4),range(3)):
        dom=[(d,m) for p,d,m in feas if le(t,p)]
        if dom and all(test(d,m) for d,m in dom):good.append(t)
    mins=[t for t in good if not any(a!=t and le(a,t) for a in good)]
    print('E6',name,len(feas),len(mins),min(map(sum,mins),default=None),mins)
    save('E6_'+name+'.csv',list('abcde'),mins)
localjoint=defaultdict(set)
for u,v in itertools.product(range(32),repeat=2):
    left=configs[16*(u%16)+v//2];right=configs[16*(u//2)+v%16]
    localjoint[left[0],right[0]].add(any(left[1:]) or any(right[1:]))
incompatible=[k for k in new if localjoint[k]=={True}]
print('incompatible local failures',len(incompatible),'union-only',len(new)-len(incompatible),'first',min(incompatible,key=rank) if incompatible else None)
print('identical profile',localjoint[strict[0]] if strict else None)
sp={tuple(map(sum,k)) for k,V in localjoint.items() if False in V}
print('score frontier',sorted(z for z in sp if not any(a!=z and le(z,a) for a in sp)))
# Count actual adjacent-profile gains in the weakest targets, to distinguish
# abstract and realized patterns. Both rectangles must satisfy separation.
for n,_,_ in [r for r in data if r[1]==low]:
    counts=Counter()
    for x in range(2,n-23):
        y=2*n-18-x
        k=16*mask[x]+mask[y];l=16*mask[x+6]+mask[y-6]
        p,q=configs[k][0],configs[l][0]
        if (p,q) in incompatible:counts['exact_gain']+=1
        if (p,q) in strict:counts['monotone_gain']+=1
    print('realized coupled gains',n,counts)
    for x in range(2,n-23):
        y=2*n-18-x
        k=16*mask[x]+mask[y];l=16*mask[x+6]+mask[y-6]
        p,q=configs[k][0],configs[l][0]
        if sum(p)>=5 and sum(q)>=5 and not ok[k] and not ok[l]:
            print('first five-five missed separately',n,x,y,p,q);break
