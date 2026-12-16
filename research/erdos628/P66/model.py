from itertools import combinations
from collections import Counter
import json
def myc(G):
    n=len(G)
    return ([S|{n+t for t in S} for S in G]+[S|{2*n} for S in G]+[set(range(n,2*n))])
def build(m):
    r=2*m+1;n=r+2;hubs={0,1}
    G=[set(range(n))-{i} for i in range(2)]+[hubs|{2+(j-1)%r,2+(j+1)%r} for j in range(r)]
    levels=[]
    for _ in range(3):
        levels.append(len(G));G=myc(G)
    return G,levels
def vertices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b
def verify_robust(G):
    B=[sum(1<<x for x in s) for s in G]
    hist=Counter();examples=[]
    for w,Gw in enumerate(B):
        for x in vertices(Gw):
            for y in vertices(Gw&B[x] & ~((2<<x)-1)):
                delta=(B[x]^B[y])&~((1<<x)|(1<<y))
                must=delta&~Gw
                if must.bit_count()>=6:hist['direct']+=1;continue
                for t in vertices(delta&Gw):
                    if (((B[t]^B[x])&~Gw)|must).bit_count()>=6:
                        must|=1<<t
                        if must.bit_count()>=6:break
                if must.bit_count()>=6:hist['two']+=1
                else:
                    hist['fail']+=1
                    if len(examples)<4:examples.append([x,y,w,must.bit_count(),delta.bit_count()])
    return dict(hist),examples
from itertools import product
from pathlib import Path
def check(m,plus):
    G,l=build(m);n=len(G);V=set(range(n));r=2*m+1
    assert m%2==0 and m>=4
    assert len(set(map(frozenset,G)))==len(G)
    assert all(i not in s and all(i in G[j] for j in s) for i,s in enumerate(G))
    def common(U):return set.intersection(*(G[i] for i in U))
    def independent(U):return all(not G[i]&U for i in U)
    def mixed(U):return {v for v in V-U if 0<len(G[v]&U)<len(U)}
    def ds(i):
        a={i}
        for d in l:a|={d+x for x in a}
        return a
    if plus:
        for j in range(2*plus):
            i=j%2
            S=ds(i)
            if j>=2:S.remove(sorted(S)[j//2])
            for t in S:G[t].add(len(G))
            G.append(S)
        n=len(G);V=set(range(n))
    assert len(set(map(frozenset,G)))==len(G)
    assert all(i not in s and all(i in G[j] for j in s) for i,s in enumerate(G))
    minimum=min(len((G[i]^G[j])-{i,j}) for i in V for j in G[i] if i<j and G[i]&G[j])
    # K_(8,r) followed by additions with seven earlier neighbours
    left=ds(0);right=set(range(2,r+2))
    assert len(left)==8 and len(right)>=7 and right<=common(left)
    W=left|right;grows=[]
    while W!=V:
        more={i for i in V-W if len(G[i]&W)>=7}
        assert more
        grows.append(len(more))
        W|=more
    inv,exceptions=verify_robust(G)
    assert not exceptions and 'fail' not in inv
    K={0,1}
    petals=range(2,2*m+1,2)
    X=ds(0)|ds(1)|set.union(*(ds(i) for i in petals))
    assert independent(ds(0)) and independent(ds(1)) and independent(X-ds(0)-ds(1))
    selected={};allF=set();all4=set();freq=Counter();rows=[];triple=set()
    for i,p in enumerate(petals):
        T=K|{p}
        assert T<=X and T<=common(T-{p})|K
        colors=[None,None]+[None if j==p else ((j-p)%r-1)%2 for j in range(2,r+2)]
        for a in range(2,5):colors.extend([a]*len(colors)+[0])
        if plus:colors.extend([1,1]*plus)
        assert len(colors)==n and all(colors[x]!=colors[y] for x in V-T for y in G[x]-T)
        R=common(T)
        assert len(R)==16 and independent(R)
        fibres=[sorted(x for x in R if colors[x]==a) for a in range(5)]
        assert sorted(map(len,fibres))==[1,1,2,4,8]
        q=p+1 if i%2==0 else p-1
        C={q}|{q+a for a in l}
        z=2+(p-2+(1 if i%2 else -1))%r
        F=frozenset(C|{z})
        assert len(F)==5 and F<=R and len({colors[x] for x in F})==5
        assert common(C)==K|{q-1,q+1}
        cand=set()
        for tup in product(*fibres):
            B=frozenset(tup)
            assert common(B)==T and common(B)&set(petals)=={p} and common(B)&{0,3}=={0}
            for A in combinations(B,4):
                assert independent(common(A)-T)
                all4.add(frozenset(A))
            cand.add(B)
        assert F in cand and len(cand)==64 and not cand&allF
        allF|=cand
        selected[p]=F
        freq.update(frozenset(a) for a in combinations(F,4))
        triple.add(len(mixed(T)))
        rows.append(dict(T=sorted(T),F=sorted(F),C=sorted(C),other=z,fibres=fibres))
    overlaps=Counter();mm=[];shared=Counter()
    for p,q in combinations(petals,2):
        T=K|{p};U=K|{q};B=selected[p];C=selected[q]
        assert len(B-C)>=len(U-T) and len(C-B)>=len(T-U)
        overlaps[len(B&C)]+=1
        if len(B&C)==4:
            H=common(B&C);assert H==T|U
            assert len(mixed(H))>=6 and len(mixed(K))>=6
            assert len(common(K))>=2*2+4
            mm.append(len(mixed(H)))
    assert overlaps[4]==m//2 and max(freq.values())==2
    # Since the F's recover distinct T, all subfamilies satisfy Hall.
    assert len(set(selected.values()))==m
    # A (6,3) split witnessed by a triangle and M^3(K3).
    B=ds(0)|ds(2)|ds(3)
    for d in l:
        B.add(2*d)
        for e in l:
            if e>2*d:B|={x+e for x in B if x<e}
    assert len(B)==31 and not (B&{1,4,5}) and all(({1,4,5}-{i})<=G[i] for i in [1,4,5])
    M=[{1,2},{0,2},{0,1}];J=[0,2,3]
    for d in l:
        J=J+[d+x for x in J]+[2*d];M=myc(M)
    assert set(J)==B and all(G[j]&B=={J[t] for t in M[k]} for k,j in enumerate(J))
    # A second test family on the same graph. P65 passes every
    # ordinary Hall test, but each pair fails simultaneous distance.
    Q=[{0,2+2*i,3+2*i} for i in range(m)]
    pool=ds(1)
    assert len(pool)==8 and independent(pool)
    assert all(common(T)==pool and T&K=={0} and all(T-{v}<=G[v] for v in T) for T in Q)
    assert all(T&U=={0} for T,U in combinations(Q,2))
    opts={frozenset(S) for S in combinations(pool,5) if common(S)&K=={0}}
    shadows={frozenset(A) for S in opts for A in combinations(S,4)}
    assert len(opts)==56>=m and len(shadows)==70
    strong=[sum(all(len(R-T)<=len(S-common(R)) for R in Q) for S in opts) for T in Q]
    assert strong==[0]*m
    # First family also passes the stronger list screen on its own.
    assert all(all(len((K|{q})-(K|{p}))<=len(S-common(K|{q})) for q in petals) for p,S in selected.items())
    info=dict(order=n,markers=2*plus,min_mixed_triangle_edge=minimum,
      matching=dict(size=m,options=len(opts),shadows=len(shadows),demand=5*m,
        shortfall=max(0,5*m-len(shadows)),empty_screened_lists=strong.count(0)),m=m,seed=[8,r],additions=grows,module_checks=inv,all_rainbow=len(allF),
      all_four_sets=len(all4),selected_four_sets=len(freq),pairs=sum(overlaps.values()),overlap=dict(overlaps),
      multiplicities=dict(Counter(freq.values())),partial_K=len(mixed(K)),partial_T=sorted(triple),
      partial_shared_union=sorted(set(mm)),split=[sorted(B),[1,4,5]])
    return info,rows
if __name__=='__main__':
    results={};rows={}
    for m in [4,8,12,44]:
        for plus in (0,1,2,3):
            info,out=check(m,plus)
            results[info['order']]=info
            rows[info['order']]=out
    Path('cases.json').write_text(json.dumps(rows,sort_keys=True,indent=1))
    print(json.dumps(results,sort_keys=True,indent=1))
