"""Check the constructions in Next.md. Python 3, standard library only."""
import argparse
import json
import random
from pathlib import Path


def edge(T, x, y):
    assert x != y and y not in T[x]
    T[x].add(y)
    T[y].add(x)


def leaf(T, x):
    T.append(set())
    edge(T, x, len(T)-1)
    return len(T)-1


def path(n):
    T = [set()]
    for i in range(n-1):
        leaf(T,i)
    return T


def family(name,d):
    # Return the tree, plus one representative of its preferred A color.
    if name == 'heavy':
        T = path(34*d+2)
        for j in range(3*d-1):
            leaf(T,0)
            leaf(T,1)
        return T,0
    if name == 'scarce':
        c = 3*d
        T = path(2*c-1)  # even indices are in B
        leaf(T,0)
        for j in range(17*d):
            leaf(T,leaf(T,2*(j%c)))
        return T,1
    if name == 'many':
        q = 14*d
        T = path(2*q-1)  # even indices are in A
        leaf(T,0)
        for j in range(6*d):
            leaf(T,leaf(T,2*(j%q)))
        return T,0
    if name in ('sparse','extra'):
        T = path((40 if name == 'sparse' else 24)*d-2)
        leaf(T,1)
        leaf(T,2)
        return T,0
    if name == 'random':
        g = random.Random(10551+d)
        T = [set()]
        for i in range(1,40*d):
            leaf(T,g.randrange(i))
        return T,0
    raise ValueError(name)


def host(n,d,style):
    h = (n+1)//2
    H = set(range(h))
    G = []
    for i in range(n):
        if i < h:
            G.append(set(range(n))-{i})
        else:
            G.append(H.copy())
    def remove(i,j):
        G[i].discard(j)
        G[j].discard(i)
    if style == 'columns':
        # Exactly d absent edges per high row, concentrated on 3d columns.
        for i in H:
            for j in range(d):
                remove(i,h+(i+j)%(3*d))
    elif style == 'internal':
        # Symmetric deletions near the antipodal high vertex.
        for i in H:
            for j in range(d//2):
                remove(i,(i+h//2-j)%h)
    elif style == 'random':
        rng = random.Random(11881+d)
        for i in sorted(H):
            for j in rng.sample(range(n),d):
                if i != j and len(G[i]) > n-d-1 and (j not in H or len(G[j]) > n-d-1):
                    remove(i,j)
    else:
        raise ValueError(style)
    assert all(i in G[j] and i != j for i in range(n) for j in G[i])
    assert {i for i in range(n) if len(G[i]) >= n-d-1} == H
    return G,H


def parts(T,root):
    color = {root:0}
    seq = [root]
    for x in seq:
        for y in T[x]:
            if y not in color:
                seq.append(y)
                color[y] = 1-color[x]
            assert color[x] != color[y]
    assert len(seq) == len(T) and sum(map(len,T)) == 2*(len(T)-1)
    A = {v for v in seq if not color[v]}
    B = set(seq)-A
    return (A,B) if len(A)<=len(B) else (B,A)


def matching(lists):
    # Iterative Hall implementation. Return position -> representative.
    f,owner = {},{}
    for root in lists:
        seq = [root]
        seen = {root}
        pred = {}
        done = False
        for u in seq:
            for y in sorted(lists[u]):
                if y in pred:
                    continue
                pred[y] = u
                if y not in owner:
                    while True:
                        v = pred[y]
                        old = f.get(v)
                        f[v] = y
                        owner[y] = v
                        if old is None:
                            break
                        y = old
                    done = True
                    break
                v = owner[y]
                if v not in seen:
                    seen.add(v)
                    seq.append(v)
            if done:
                break
        assert done
    return f


def embed(T,root,G,H):
    n,k = len(G),len(T)-1
    d = n-k-1
    A,B = parts(T,root)
    a,b = len(A),len(B)
    C = {v for v in B if len(T[v])>=2}
    U = {v for v in B if len(T[v])>=3}
    la,lb = sum(len(T[x])==1 for x in A), b-len(C)
    c,delta = len(C),b-a
    m = k+1-la-lb
    assert 20*d <= b or 20*d+9*(la+lb) <= k+18
    assert 2*len(H) >= n and all(len(G[x]) >= k for x in H)
    f,used = {},set()
    info = dict(n=n,k=k,d=d,a=a,b=b,la=la,lb=lb,c=c,m=m,
                cherries=0,arms=0,reversed=0,low_arms=0)
    def put(u,x):
        assert u not in f and x not in used
        assert all(f[v] in G[x] for v in T[u] if v in f)
        f[u] = x
        used.add(x)
    def choose(u,pool):
        cand = pool-used
        for v in T[u]:
            if v in f:
                cand &= G[f[v]]
        assert cand
        put(u,min(cand))
    def place_forest(rows,cols,prefer=None):
        remaining = rows | cols
        while remaining:
            r = prefer if prefer in remaining else min(remaining)
            seq = [r]
            remaining.remove(r)
            for u in seq:
                choose(u, X if u in rows else Good)
                kids = T[u]&remaining
                remaining -= kids
                seq.extend(sorted(kids))
    def finish():
        for u in sorted(set(range(k+1))-f.keys()):
            assert len(T[u]) == 1 and f[next(iter(T[u]))] in H
            choose(u,set(range(n)))
        assert len(f) == len(set(f.values())) == k+1
        assert all(f[v] in G[f[u]] for u in range(k+1) for v in T[u])
        info['embedding'] = [f[u] for u in range(k+1)]
        return info
    def arms_at(Z):
        ans = []
        for u in sorted(Z):
            for v in sorted(T[u]):
                if len(T[v])==2:
                    w = next(iter(T[v]-{u}))
                    if len(T[w]) == 1 and len(T[u]) >= 2:
                        ans.append((u,v,w))
        return ans
    def insert_arms(arms,ordinary):
        p = len(arms)
        P,R = X-used,Y-used
        plain = [a for a in arms if a[0] in ordinary]
        low = [a for a in arms if a[0] not in ordinary]
        assert len(P)==p and len(R)>=max(p+d,3*d)
        assert all(f[u] in H for u,_,_ in plain)
        assert not low or len(plain) >= M
        info.update(arms=p,low_arms=len(low))
        for u,v,w in low:
            assert len(P-G[f[u]]) <= M
            choose(v,P)
        S = sorted(P-used)
        assert len(S) == len(plain)
        shifts = []
        for i in range(len(S)):
            sh = S[i:]+S[:i]
            bad = [(a,x) for a,x in zip(plain,sh) if x not in G[f[a[0]]]]
            if len(bad) <= d:
                shifts.append((len(bad),i))
        # Stress the reversal mechanism with the largest admissible conflict count.
        nb,shift = max(shifts) if shifts else (0,0)
        info['reversed'] = nb
        for (u,v,w),x in zip(plain,S[shift:]+S[:shift]):
            if x not in G[f[u]]:
                put(w,x)
                choose(v,R)
            else:
                put(v,x)
        for u,v,w in arms:
            if w not in f:
                choose(w,R)
    if m <= len(H)-d:
        info['case'] = 'high'
        X,Good = H,set()
        place_forest({v for v in range(k+1) if len(T[v])>=2},set())
        return finish()
    case = ('III' if la>=4*d else 'IV') if lb<d else ('I' if 5*c>=17*d else 'II')
    if 20*d > b:
        case = 'few'
    g = min(c,(delta+d+1)//2) if case=='II' else 0
    M = (5*d)//4 if case in ('I','II') else a//4
    X = set(sorted(H)[:a+g])
    Y = set(range(n))-X
    Q = {y for y in Y if len(X-G[y])>M}
    Good = Y-Q
    assert (M+1)*len(Q) <= d*len(X)
    info.update(case=case,g=g,M=M,q=len(Q))
    def neighbors(W):
        return set().union(*(T[v] for v in W))
    if case == 'I':
        j = lb//d
        W = {v for v in C if len(T[v])>j+1}
        assert 2*len(W)+M <= c
        info['heavy'] = len(W)
        place_forest(neighbors(W),W)
        for u in sorted(A-f.keys()):
            choose(u,X)
        for v in sorted(C-f.keys()):
            choose(v,Y)
    elif case == 'II':
        arms = arms_at(C)
        total = {u:sum(x==u for x,_,_ in arms) for u in C}
        top = set(sorted(C,key=lambda z:(-total[z],z))[:g])
        centers = {v for _,v,_ in arms}
        assert len(arms) >= a-2*la-c-delta+2 and b-len(Q)>=c
        place_forest(top | (A-centers),C-top,min(top))
        insert_arms(arms,top)
    elif case == 'III':
        arms = arms_at(A)
        ends = {w for _,_,w in arms}
        centers = {v for _,v,_ in arms}
        assert len(arms) >= la-2*(lb-delta-1)
        place_forest(neighbors(U),U)
        for u in sorted(A-ends-f.keys()):
            choose(u,X)
        for v in sorted(B-centers-f.keys()):
            choose(v,Y)
        insert_arms(arms,A)
    else:
        t = max(0,len(Q)-d)
        tp = max(0,t-lb)
        e = la+lb-2
        assert a >= 7*d and a-M >= 2*tp+3*(lb-delta-1)
        assert b>=t+2*d+2*M+e and (lb>=t or b>=2*t-lb+3*len(U)+e)
        info.update(cherries=tp,forced_columns=t)
        S = neighbors(U)
        if tp:
            # Keep a forest of maximum degree two. Pick successive end edges.
            E,deg = {},{u:0 for u in A}
            for v in sorted(C-U):
                if not (T[v]&S) and all(deg[u]<2 for u in T[v]):
                    E[v] = T[v]
                    for u in T[v]:
                        deg[u] += 1
            assert len(E) >= 2*tp
            for _ in range(tp):
                v = next(v for v in E if any(deg[u]==1 for u in E[v]))
                for x in [w for w in E if E[w]&T[v]]:
                    for u in E.pop(x):
                        deg[u] -= 1
                y = next(y for y in sorted(Q-used) if len(G[y] & (X-used))>=2)
                put(v,y)
                for u in sorted(T[v]):
                    choose(u,X)
        place_forest(S,U)
        for u in sorted(A-f.keys()):
            choose(u,X)
        for u in sorted(B-C)[:t-tp]:
            choose(u,Q)
        leftover = sorted(B-f.keys())
        R = set(sorted(Good-used)[:len(leftover)])
        assert len(R) == len(leftover)
        lists = {v:set.intersection(R,*(G[f[x]] for x in T[v])) for v in leftover}
        assert all(len(R-opts)<=2*d for opts in lists.values())
        assert all(sum(y not in opts for opts in lists.values())<=2*M+la+delta-1 for y in R)
        for v,y in matching(lists).items():
            put(v,y)
    return finish()


def word_sweep():
    """All 64 graphs on four labeled vertices, including empty and overlapping lists."""
    from itertools import combinations, permutations
    vertices = list(range(4))
    words = list(permutations(vertices))
    trees = [path(2),path(3),path(4),[{1,2,3},{0},{0},{0}]]
    edges = list(combinations(vertices,2))
    subsets = [{i for i in vertices if mask>>i&1} for mask in range(16)]
    for mask in range(64):
        G = [set() for _ in vertices]
        for j,(v,w) in enumerate(edges):
            if mask>>j&1:
                edge(G,v,w)
        checked = equal = positive = overlap = 0
        for T in trees:
            U,V = parts(T,0)
            copies = [(f,set(f)) for f in permutations(vertices,len(T))
                      if all(f[j] in G[f[i]] for i in range(len(T)) for j in T[i])]
            for X in subsets:
                for Y in subsets:
                    allowed = [X if i in U else Y for i in range(len(T))]
                    present = [(f,S) for f,S in copies if all(y in allowed[i] for i,y in enumerate(f))]
                    M = sum(len(G[x]&Y) for x in X)
                    cost = (len(V)-1)*len(X)+(len(U)-1)*len(Y)
                    if M > cost:
                        assert present
                    for r in range(len(T)):
                        good = marks = 0
                        for word in words:
                            x = word[0]
                            if x not in allowed[r]:
                                continue
                            markset = G[x] & (Y if r in U else X)
                            for j in range(1,4):
                                if word[j] not in markset:
                                    continue
                                marks += 1
                                if any(f[r] == x and S.issubset(word[:j+1]) for f,S in present):
                                    good += 1
                        assert marks == M*6 and marks <= good+cost*6
                        checked += 1
                        equal += marks == good+cost*6
                        positive += M > cost
                        overlap += bool(X&Y)
        yield dict(mask=mask,checked=checked,equal=equal,positive=positive,overlap=overlap)


def boundary(a):
    T = path(2*a-1)
    for i in range(a):
        if i not in (1,2):
            leaf(T,2*i)
    k,h = 3*a-4,2*a-2
    H = set(range(h))
    G = [H-{x} for x in H]+[set() for _ in H]
    for x in range(h):
        for j in range(a-1):
            edge(G,h+x,(x+j)%h)
    assert all(len(G[x]) == k for x in H) and all(len(G[h+x])==a-1 for x in H)
    assert len(T) == k+1 and len(parts(T,0)[0]) == a
    f = {1:h,0:0,2:1}
    f.update({i:i-1 for i in range(3,2*a-1)})
    for v in range(2*a-1,k+1):
        f[v] = min(G[f[next(iter(T[v]))]]-set(f.values()))
    assert len(set(f.values())) == k+1 and all(f[v] in G[f[u]] for u in f for v in T[u])
    return dict(a=a,k=k,n=2*h,embedding=[f[i] for i in range(k+1)])


def obstruction(D):
    k,h = 2*D,4*D
    G = [set() for i in range(2*h)]
    for x in range(h):
        for j in range(1,D//2+1):
            edge(G,x,(x+j)%h)
        for j in range(D):
            edge(G,h+x,(x+j)%h)
    assert all(len(G[x])==k and len(G[h+x])==D for x in range(h))
    T = path(k-1)
    leaf(T,2)
    leaf(T,5)
    A,B = parts(T,0)
    assert min(sum(len(T[v])>=2 for v in Z) for Z in (A,B)) == D-2
    charge = [sum(2 if y<h else 1 for y in G[x]) if x<h else 3*len(G[x]) for x in range(2*h)]
    assert max(charge) == 3*D < 4*(D-3)
    f = list(range(k-1))+[h+2,h+5]
    assert len(set(f)) == k+1 and all(f[v] in G[f[u]] for u in range(k+1) for v in T[u])
    return dict(D=D,n=2*h,k=k,embedding=f)


def charged_sweep():
    """Count actual prefix placements, including dormant or compulsory leaves."""
    from itertools import combinations, permutations
    Z = set(range(4))
    words = list(permutations(sorted(Z)))
    trees = [path(2),path(3),path(4),[{1,2,3},{0},{0},{0}]]
    edges = list(combinations(sorted(Z),2))
    for mask in range(64):
        G = [set() for _ in Z]
        for j,(v,w) in enumerate(edges):
            if mask>>j&1:
                edge(G,v,w)
        checked = equal = positive = extra = 0
        for T in trees:
            F = range(len(T))
            P,Q = parts(T,0)
            copies = [(f,set(f)) for f in permutations(range(4),len(T))
                      if all(f[j] in G[f[i]] for i in F for j in T[i])]
            for U,V in ((P,Q),(Q,P)):
                for scheme in range(2):
                    ts = {i:1 if scheme==0 else (i+1)%3 for i in V}
                    for idx in range(16):
                        X = {x for x in Z if idx>>x&1}
                        for Y in (Z, Z-{0}):
                            allowed = [X if i in U else Y for i in F]
                            placements = []
                            for f,S in copies:
                                if not all(y in allowed[i] for i,y in enumerate(f)):
                                    continue
                                parents = [f[i] for i in V if f[i] not in X for _ in range(ts[i])]
                                for leaves in permutations(sorted(X-S),len(parents)):
                                    if all(z in G[y] for y,z in zip(parents,leaves)):
                                        placements.append((f,S.union(leaves)))
                                        extra += bool(leaves)
                            M = sum(len(G[x]&Y) for x in X)
                            cost = (len(V)-1)*len(X)+(len(U)-1)*len(Y)+sum(ts.values())*len(Y-X)
                            if M > cost:
                                assert placements
                            for r in F:
                                good = marks = 0
                                for word in words:
                                    x = word[0]
                                    if x not in allowed[r]:
                                        continue
                                    markset = G[x] & (Y if r in U else X)
                                    for j in range(1,4):
                                        if word[j] in markset:
                                            marks += 1
                                            good += any(f[r]==x and W.issubset(word[:j+1])
                                                        for f,W in placements)
                                assert marks == 6*M and marks <= good+6*cost
                                checked += 1
                                equal += marks == good+6*cost
                                positive += M > cost
        yield dict(mask=mask,checked=checked,equal=equal,positive=positive,active=extra)


def charged_boundary(r,tip,drop):
    # Two disjoint identical blocks take us outside the small-order range.
    if tip == 'R':
        m,b = 2*r-1,2*r-3
        T = path(m)
        for i in [0,r-1]+list(range(1,r-3)):
            leaf(T,2*i)
        for i in range(r-3-drop):
            leaf(T,2*i+1)
        root = 0
    else:
        m,b = 2*r+1,2*r-1
        T = path(m)
        for i in [0,r]+list(range(1,r-2-drop)):
            leaf(T,2*i)
        for i in range(r-2):
            leaf(T,2*i+1)
        root = 1
    k = len(T)-1
    assert 2*m == k+5+drop and m == sum(len(N)>1 for N in T)
    A = {v for v in range(m) if v%2==root}
    A |= {v for v in range(m,k+1) if next(iter(T[v]))%2 != root}
    B = set(range(k+1))-A
    a = b-drop
    assert (len(A),len(B)) == (a,b)
    h = m-1
    G = [set() for _ in range(4*h)]
    for base in (0,2*h):
        for i in range(h):
            for j in range(i+1,h):
                if tip == 'C' and (j-i in (1,h-1) or drop and j-i==h//2):
                    continue
                edge(G,base+i,base+j)
            for j in range(a-1 if tip=='R' else h):
                edge(G,base+h+i,base+(i+j)%h)
    assert all(len(G[i])==k if i%(2*h)<h else len(G[i])<k for i in range(4*h))
    assert k == m+a-3
    if tip == 'R':
        s = m-2
        assert len(T[s])==2 and s in B
        f = {s:h,s-1:0,s+1:1}
        for i in range(s-1):
            f[i] = i+2
        for v in range(m,k+1):
            f[v] = min(G[f[next(iter(T[v]))]]-set(f.values()))
    else:
        f = {v:i for i,v in enumerate(sorted(A))}
        f.update({v:h+i for i,v in enumerate(sorted(B))})
    assert len(set(f.values())) == k+1 and all(f[v] in G[f[u]] for u in f for v in T[u])
    return dict(tip=tip,r=r,n=4*h,k=k,a=a,b=b,m=m,drop=drop,
                embedding=[f[i] for i in range(k+1)])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jsonl',type=Path)
    ap.add_argument('--words',type=Path)
    ap.add_argument('--charged',type=Path)
    args = ap.parse_args()
    if args.charged:
        checks = list(charged_sweep())
        print(len(checks), 'charged graphs', {z:sum(w[z] for w in checks) for z in ('checked','positive','equal','active')})
        with args.charged.open('w') as out:
            for test,batch in [('charged',checks),
                               ('tips',[charged_boundary(i,tip,drop) for i in range(5,17)
                                        for tip in ('R','C') for drop in (0,1)])]:
                print(test,len(batch))
                for z in batch:
                    print(json.dumps(dict(test=test,**z)),file=out)
    if args.words:
        checks = list(word_sweep())
        print(len(checks), 'graphs', {z:sum(w[z] for w in checks) for z in ('checked','positive','equal','overlap')})
        with args.words.open('w') as out:
            for test,batch in [('prefix',checks),('boundary',[boundary(i) for i in range(4,21)]),
                               ('obstruction',[obstruction(i) for i in range(16,49,2)])]:
                print(test,len(batch))
                for z in batch:
                    print(json.dumps(dict(test=test,**z)),file=out)
    rows = []
    for name in ('heavy','scarce','many','sparse','extra','random'):
        for d in range(5,13):
            T,root = family(name,d)
            for style in ('columns','internal','random'):
                G,H = host(len(T)+d,d,style)
                res = embed(T,root,G,H)
                rows.append(dict(tree=name,host=style,**res))
    from collections import Counter
    print(len(rows),'verified copies',dict(Counter(z['case'] for z in rows)))
    for tag in ('cherries','arms','low_arms','reversed'):
        print(tag,sum(x[tag] for x in rows))
        assert sum(x[tag] for x in rows)>0
    if args.jsonl:
        with args.jsonl.open('w') as out:
            for z in rows:
                print(json.dumps(z),file=out)


if __name__=='__main__':
    main()
