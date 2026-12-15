"""Finite checks for Far.md. Python 3 only. Run python3 check_far.py."""
import argparse
import json
from itertools import count
from pathlib import Path


def tree(order, edges):
    adj = [set() for _ in range(order)]
    for a, b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    assert sum(map(len, adj)) == 2*(order - 1)
    return adj


def path(n):
    return tree(n, [(i, i+1) for i in range(n-1)])


def add(F, p, t=1):
    for _ in range(t):
        F[p].add(len(F))
        F.append({p})


def two_colors(F):
    colors = {0: 0}
    todo = [0]
    for v in todo:
        for w in F[v]:
            if w not in colors:
                colors[w] = 1-colors[v]
                todo.append(w)
            assert colors[v] != colors[w]
    assert len(colors) == len(F) and sum(map(len,F)) == 2*len(F)-2
    return [[v for v in range(len(F)) if colors[v] == i] for i in (0,1)]


def bounds(T):
    A, B = sorted(two_colors(T), key=len)
    m = sum(len(N) > 1 for N in T)
    k = len(T)-1
    d = max(2, m-4)
    old, pivot = [], []
    for X, Y in ((A,B),(B,A)):
        p = len(X)-1
        q = sum(len(T[x]) > 1 for x in Y)-1
        old.append(p+q+d+min(d,p))
        benefits = {v: sum(len(T[w]) == 1 for w in T[v])-1
                    for v in Y if len(T[v]) > 1}
        # Best nonempty subset of adjacent nonleaves at any pivot.
        scores = []
        for x in X:
            if len(T[x]) <= 1:
                continue
            candidates = [benefits[v] for v in T[x] if v in benefits]
            if candidates:
                scores.append(1 + max(max(candidates),
                    sum(b for b in candidates if b > 0) if max(candidates) >= 0 else -1))
        pivot.append(2*p+q+d-max(scores))
    return dict(k=k, a=len(A), b=len(B), m=m, old=min(old), pivot=min(pivot))


def front(u, parity):
    # parity=0 even k, parity=1 odd k.
    T = path(2*u)
    for i in range(2*u):
        if i not in (1,2,3,4):
            add(T, i, 2+parity if i == 0 else 3)
    z = bounds(T)
    assert (z['a'],z['b'],z['k'],z['m']) == (4*u-7+parity,4*u-6,8*u-14+parity,2*u)
    assert z['old'] > z['k'] and z['pivot'] > z['k']
    assert 5*z['a'] > z['k']+9 and z['b'] == 2*z['m']-6
    return z


def layered(u, case):
    if case == 'exchange':
        backbone, extra, side = 18*u, u, 37*u-3
    elif case == 'joint':
        backbone, extra, side = 12*u+4, u, 26*u+4
    else:
        backbone, extra, side = 2*u, 2*u, 10*u-4
    D = path(backbone)
    for i in range(extra):
        j = i % (backbone//2)
        add(D, 2*j)
        add(D, backbone-1-2*j)
    m = len(D)
    rho = sum(len(N)==1 for N in D)
    A, B = two_colors(D)
    assert len(A) == len(B)
    p1 = m//2-1
    f = rho//2
    t = (2*m+rho-2)//3
    two_d_s = m+t-2
    two_d_b = max(2*(m-rho-2),m-2+p1)
    two_d_f = max(2*(m-f-2),m-2+p1-f)
    T = [N.copy() for N in D]
    for X in (A,B):
        leaves = [x for x in X if len(D[x]) == 1]
        assert len(leaves) == f
        for i in range(side-m//2):
            add(T, leaves[i % f])
    z = bounds(T)
    assert (z['a'],z['b'],z['m']) == (side,side,m)
    assert side < 2*m-6
    if case == 'exchange':
        assert 2*(m-2)+two_d_s <= 2*side < 2*(m-2)+min(two_d_f,two_d_b)
    if case == 'joint':
        assert 7*side == 13*m-24
        assert two_d_b == two_d_s == 2*(side-m+2)
    if case == 'prune':
        assert 2*(m-2)+two_d_f <= 2*side < 2*(m-2)+min(two_d_b,two_d_s)
    return dict(**z, rho=rho, t=t, twice_split=two_d_s,
                twice_second=two_d_b, twice_pruned=two_d_f)


def swaps(T, G, H, root, start, t):
    m = len(T)
    rho = sum(len(N) == 1 for N in T)
    assert 3*t >= 2*m+rho-4 and start in H
    assert all(len(G[x]) >= m-1 if x in H else len(G[x]) >= t and G[x] <= H
               for x in range(len(G)))
    f = {root:start}
    used = {start}
    moves = 0

    def verify():
        assert set(f.values()) == used and len(f) == len(used)
        for u,v in f.items():
            if v not in H:
                assert T[u] <= f.keys()
            assert all(f[w] in G[v] for w in T[u] if w in f)

    verify()
    while len(f) < m:
        x,w = next((u,w) for u in f for w in sorted(T[u]) if w not in f)
        assert f[x] in H
        A = G[f[x]]-used
        if A & H:
            f[w] = min(A & H)
            used.add(f[w])
            verify()
            continue
        C = sorted(T[w]-f.keys())
        d = len(C)
        y = min(A)
        for i in count():
            assert i <= d and len(A) >= d+1-i
            good = next((z for z in sorted(A) if len(G[z]-used) >= d),None)
            if good is not None:
                f[w] = good
                used.add(good)
                for child, host in zip(C,sorted(G[good]-used)):
                    f[child] = host
                    used.add(host)
                verify()
                break
            z = min(A-{y})
            B = {u for u,v in f.items() if v not in G[z]}
            s = m-len(f)-d
            assert s >= 1 and len(B) <= m-t-s-1
            saturated = [u for u,v in f.items() if v in G[y] and
                         T[u] <= f.keys() and not (T[u] & B)]
            assert saturated
            v = saturated[0]
            assert v != x
            used.remove(f[v])
            f[v] = z
            used.add(z)
            A.remove(z)
            moves += 1
            verify()
    return dict(m=m, t=t, moves=moves, embedding=[f[i] for i in range(m)])


def force(j):
    m,t = 4*j,3*j-1
    T = path(t+1)
    add(T,t,j)
    H = set(range(t))
    G = [(set(range(m)) if i in H else H)-{i} for i in range(m)]
    z = swaps(T,G,H,0,0,t)
    assert z['moves'] == j
    return z


def profiles(m):
    # Record the largest bound actually needed among all integer leaf counts.
    d2, worst = 0, []
    for rho in range(2,m-2):
        t = (2*m+rho-2)//3
        assert 3*t >= 2*m+rho-4
        b = min(m+t-2, max(2*(m-rho-2),m-2+(m//2-1)))
        assert 7*b <= 12*m-20
        if b > d2:
            d2, worst = b, []
        if b == d2:
            worst.append(rho)
    return dict(m=m, profiles=m-4, worst_twice=d2, leaf_counts=worst)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--jsonl', type=Path)
    args = parser.parse_args()
    batches = {
        'front': [front(u,p) for u in range(5,21) for p in (0,1)],
        'exchange': [layered(u,'exchange') for u in range(2,13)],
        'joint': [layered(u,'joint') for u in range(2,13)],
        'prune': [layered(u,'prune') for u in range(2,13)],
        'force': [force(j) for j in range(1,33)],
        'profiles': [profiles(m) for m in range(5,501)],
    }
    if args.jsonl:
        with args.jsonl.open('w') as out:
            for test, rows in batches.items():
                for row in rows:
                    print(json.dumps(dict(test=test,**row)), file=out)
    print({key: len(items) for key,items in batches.items()})
    print('individual inequality checks',sum(z['profiles'] for z in batches['profiles']))
    print('verified exchanges',sum(z['moves'] for z in batches['force']))


if __name__ == '__main__':
    main()
