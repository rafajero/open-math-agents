"""P76 finite checks. No graph satisfying the full residual hypotheses is asserted."""
from itertools import product, combinations as choose, combinations_with_replacement
import json
def model(n):
    h,b,u=0,1,2
    W=set(range(3+7*n)); H={h,b,u}
    adj={x:set() for x in W}
    def edge(x,y):
        adj[x].add(y);adj[y].add(x)
    def clique(A):
        for x,y in choose(A,2):edge(x,y)
    def common(A):return W.intersection(*(adj[x] for x in A))
    def proper(f,D):return all(f[x]!=f[y] for x in D for y in adj[x]&D)
    clique(H);f={h:3,b:1,u:0};rows=[]
    for i in range(n):
        j=3+7*i;x,y,z=range(j,j+3);Q={x,y,z};R=set(range(j+3,j+7));rows.append((Q,R))
        clique(Q);edge(b,x);edge(u,y)
        for t,v in product(Q,R|{h}):edge(t,v)
        f.update({x:0,y:1,z:2});f.update(dict.fromkeys(R,3))
    assert proper(f,W) and proper(f,W-H)
    assert any(len(A)==4 and all(x in adj[y] for x,y in choose(A,2)) for A in [rows[0][0]|{h}])
    U=set();C=0
    fails=0
    for Q,R in rows:
        F=common(Q); C=W-Q-F
        assert F==R|{h} and proper(f,C)
        assert any((T|{min(B)})<=C for T,B in rows)
        assert all(not (adj[z]&C) for z in R)
        flat=dict(f);flat.update(dict.fromkeys(F,4))
        assert proper(flat,W-Q) and len({flat[v] for v in F})==1
        for x,z in product(Q,F):
            assert common((Q-{x})|{z})=={x}
            fails+=1
    return dict(vertices=len(W),rows=n,core_rank=4,private_list_sizes=[5]*4,mono=True,faces_only_one_extension=fails)
def stars():
    cells=list(product(range(3),range(5)));counts=[0]*4
    for mask in range(1<<15):
        s=[r for j,r in enumerate(cells) if mask>>j&1]
        if any(x!=y and z!=w for (x,z),(y,w) in choose(s,2)):continue
        if any(sum(y==x for y,_ in s)>2 for x in range(3)):continue
        assert len(s)<=3 and (len(s)<3 or len(set(z for _,z in s))==1)
        counts[len(s)]+=1
    return dict(masks=1<<15,by_size=counts)
def prices():
    checks=0
    for p in range(1,26):
        for a in range(26):
            for g in range(a,26):
                for k in range(min(2,g-a)+1):
                    assert (a-p)*(a-p-1)+a*(g-a)>=p*k
                    checks+=1
    assert (0-3)*(0-4)<3*5
    return dict(tests=checks,uncapped_failure=dict(p=3,a=0,g=5,loss=12,target=15))
def parts(s=(0,)):
    if len(s)==5:yield s;return
    for x in range(max(s)+2):yield from parts(s+(x,))
def inspect():
    count=valid=0
    for p in combinations_with_replacement(list(parts()),3):
        count+=1
        if any(sum(x.count(x[i]) for x in p)!=9 for i in range(5)):continue
        if all(1<=sum(x[i]==x[j] for x in p)<=2 for i,j in choose(range(5),2)):valid+=1
    assert count==24804 and valid==0
    return dict(partition_triples=count,compatible=valid)
print(json.dumps([model(25),stars(),prices(),inspect()],indent=2))
