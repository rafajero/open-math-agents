"""Enumerate synchronous masks; bit i in V is the mark at 2n-x-6i."""
from itertools import product
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv
out=Path(__file__).parent
def dump(name,header,rows):
    with (out/name).open('w') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)
def bits(u):return [i for i in range(4) if u>>i&1]
def reversal(v):return sum(1<<(3-j) for j in bits(v))
def local(u,v):
    A,B=bits(u),bits(v)
    rows=[[i for i in A if h+1-i in B] for h in range(5)]
    def center(d):return any(i+d in rows[h] for h in (2-d,2,2+d) for i in rows[h])
    mix=any(3-i in B and abs(i-j) in (1,2) and abs(3-i-k) in (1,2) and abs(i-j)!=abs(3-i-k) for i in A for j in A for k in B)
    return tuple(map(len,rows)),center(1),center(2) or mix
def le(a,b):return all(x<=y for x,y in zip(a,b))
T={};E=[];patterns=[]
for u,v in product(range(16),repeat=2):
    p,s,r=local(u,reversal(v));w=sum(p)
    T[u,v]=w if not(s or r) else 99
    if T[u,v]!=99:E.append((u%8+8*(v%8),u//2+8*(v//2),w))
    if not s and p[3]>=2 and p[4]>=1:patterns.append((u,reversal(v)))
def labels(U,V):return tuple(T[U>>k&15,V>>k&15] for k in range(3))
bad=Counter(labels(U,V) for U,V in product(range(64),repeat=2) if max(labels(U,V))<99)
allsc=set(tuple(sum(local(U>>k&15,reversal(V>>k&15))[0]) for k in range(3)) for U,V in product(range(64),repeat=2))
front=[a for a in bad if not any(a!=b and le(a,b) for b in bad)]
pairs={a[:2] for a in bad}|{a[1:] for a in bad}
# all two-window failures directly (a third failing extension need not exist)
pairs={tuple(T[U>>k&15,V>>k&15] for k in range(2)) for U,V in product(range(32),repeat=2)};pairs={p for p in pairs if max(p)<99}
candidates=[a for a in product(range(7),repeat=3) if any(le(a,b) for b in allsc) and not any(le(a,b) for b in front) and all(any(le(p,b) for b in pairs) for p in [a[:2],a[1:]])]
mins=sorted(a for a in candidates if not any(b!=a and le(b,a) for b in candidates))
print('bad triples and assignments',len(bad),sum(bad.values()),'front',sorted(front),'mins',mins,'646',bad[6,4,6],flush=True)
dump('triples.csv',['left','middle','right','failures'],[(*a,bad[a]) for a in sorted(bad)])
def relax(q):
    a,b=q.numerator,q.denominator;p=[0]*64
    for i in range(64):
        z=p.copy()
        for s,t,w in E:z[t]=max(z[t],p[s]+b*w-a)
        if z==p:return p
        p=z
qs=sorted({Fraction(a,b) for b in range(1,65) for a in range(6*b+1)})
l,h=0,len(qs)-1
while l<h:
    m=(l+h)//2
    if relax(qs[m]) is None:l=m+1
    else:h=m
q=qs[l];p=relax(q);a,b=q.numerator,q.denominator
tight=[(s,t,w) for s,t,w in E if p[t]==p[s]+b*w-a]
def path(s,end,seen):
    if s==end:return []
    for z,t,w in tight:
        if z==s and t not in seen:
            r=path(t,end,seen|{t})
            if r is not None:return [(z,t,w)]+r
for s,t,w in tight:
    r=path(t,s,{t})
    if r is not None:cycle=[(s,t,w)]+r;break
print('graph',len(E),'mean',q,'C',max(p),'cycle',cycle)
dump('edges.csv',['source','target','score'],E);dump('potential.csv',['state','potential'],enumerate(p))
minimal=[(u,v) for u,v in patterns if not any((i,j)!=(u,v) and i&u==i and j&v==j for i,j in patterns)]
for u,v in minimal:
    A,B=bits(u),bits(v);print('pattern',A,B)
    for m in [2,3,5,7,11]:
        counts=[m-len({-6*i%m for i in A}|{(2*n-18+6*j)%m for j in B}) for n in range(m)]
        print(m,counts)
print('compatible patterns',len(patterns))
exact=sorted((a for a in allsc if a not in bad and a[:2] in pairs and a[1:] in pairs),key=lambda x:(sum(x),x))
print('exact minima',[a for a in exact if sum(a)==sum(exact[0])])
walks=Counter((w,v,z) for s,t,w in E for t2,k,v in E if t==t2 for k2,end,z in E if k==k2)
assert walks==bad
mod_rows=[]
for u,v in minimal:
    for m in [2,3,5,7,11]:
        for n in range(m):
            allowed=set(range(m))-({-6*i%m for i in bits(u)}|{(2*n-18+6*j)%m for j in bits(v)})
            mod_rows.append((u,v,m,n,' '.join(map(str,sorted(allowed)))))
dump('residues.csv',['left_mask','ascending_right_mask','prime','n_mod_prime','allowed_x'],mod_rows)
