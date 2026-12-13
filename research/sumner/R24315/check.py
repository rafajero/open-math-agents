"""Reproducible boundary, recurrence and median-order tests. No tournament census."""
import csv,sys,random
from collections import Counter
out=csv.writer(sys.stdout)
out.writerow(['family','key','s','a_or_deleted','order','parents_or_k','steps_or_gain','bound_or_margin','pass'])
stats=Counter()
def row(t,key,*values):
    stats[t,values[-1]]+=1
    out.writerow([t,key,*values])
def run(s,a):
    v=2*(a+2*s)
    for i in range(6):
        m=4*s if i<3 else 4*s-(2 if s<=11 else 4)
        assert v>=m and (i<5 or s>=16)
        v=(v+m-2)//2
        if v+i+1<=4*s+2:
            return i+1,v
    raise AssertionError
def greedy(s,e,a,N,seed):
    # Build two outward trees with exactly a parents including their common origin.
    rng=random.Random(seed)
    children=[[] for _ in range(2*s+1-e)]
    idx=1
    left=max(1,a-1-(s-1))
    right=min(s-e-1,a-2)
    first=rng.randint(left,right)
    for length,p in ((s-e,first),(s,a-1-first)):
        children[0].append(idx)
        for i in range(1,p):
            children[idx+i-1].append(idx+i)
        children[idx+p-1].append(idx+p)
        for i in range(p+1,length):
            children[idx+rng.randrange(p)].append(idx+i)
        idx+=length
    assert sum(bool(c) for c in children)==a
    # A tournament order with the prefix half condition. The tight version alternates.
    pending=[(0,0)]
    pos={0:0}
    arcs={}
    for j in range(1,N):
        winner=set()
        for i in range(j):
            diff=j-i
            if diff==1:arcs[i]=0
            edge=(2*arcs[i]<diff or (seed%2 and rng.random()<0.25))
            arcs[i]+=int(edge)
            assert diff<=2*arcs[i]
            if edge:winner.add(i)
        for t,(i,w) in enumerate(pending):
            if i in winner:
                k=children[w].pop(0)
                if not children[w]:pending.pop(t)
                pos[k]=j
                if children[k]:pending.append((j,k))
                break
    assert not pending and len(pos)==2*s+1-e
    return max(pos.values())+1
for s in range(6,39):
    N=4*s-(2 if s<=11 else 4)
    for a in range(2,2*s+1):
        j,v=run(s,a)
        row('chain',f'{s}.{a}',s,a,N,0,j,v,1)
    for e in range(1 if s<=11 else 2):
        for a in range(3,2*s-e):
            if 2*(2*s+1-e)+1<=N+a+2:
                for seed in (0,1,2,3):
                    used=greedy(s,e,a,N,seed)
                    row('median',f'{s}.{e}.{a}.{seed}',s,e,N,a,seed,used,1)
            else:
                assert s>=12 and e==0 and a<=4
                assert N//4<=s-1 and N-s+1<128 and N-s-4-6>=2*s-2
                row('star',f'{s}.{a}',s,e,N,a,6,N-s-10,1)
    k,l=18,8
    u=4*s-4-k
    g=(k+1)*(u-2*s+3)*(8*(u-3*s+2)-9+8*l-8)-u*(9*(u-1)+4*l*(l+1))
    valid=int(u>=3*s and g>0)
    assert valid==(s>=35)
    row('refund',s,s,0,4*s-4,k,l,g,valid)
print(stats,file=sys.stderr)
