"""Finite checks of the two tails at order 2D. Python 3.11+, assertions on.

A tournament clique F gives the exact host chromatic number. F is expensive.
The tests exercise the local hypotheses of the prefix/tail argument directly,
without claiming the cheap-palette branch must be selected on these examples.
"""
import csv
import io
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

buf = io.StringIO(newline='')
writer = csv.writer(buf, lineterminator='\n')
writer.writerow(('perfil','grupo','c','b','i','j','via','testemunha'))
counts = Counter()
seen = set()


def put(group, c, b, i, j, mode, data):
    ident = f'{group}-{c}-{b}-{i}-{j}'
    assert ident not in seen
    seen.add(ident)
    counts[group, mode] += 1
    writer.writerow((ident, group, c, b, i, j, mode, data))


def paths(W, m, length, A, I):
    """A cycle, then closure under predecessors as in BSStart."""
    assert 0 < length <= m
    assert all(len(I[v] & W) >= m for v in W)
    p = [min(W)]
    while options := (I[p[0]] & W) - set(p):
        p.insert(0, min(options))
    end = max(i for i, v in enumerate(p) if v in I[p[0]])
    cycle = p[:end+1]
    assert len(cycle) >= m
    tails = {v: (cycle[k:]+cycle[:k])[:length] for k, v in enumerate(cycle)}
    while True:
        a = next(((u,v) for u in sorted(W-tails.keys()) for v in sorted(tails)
                  if v in A[u]), None)
        if a is None:
            break
        u, v = a
        tails[u] = [u]+tails[v][:length-1]
    S = set(tails)
    assert len(S) >= 2*m+1
    for v, q in tails.items():
        assert I[v] & W <= S and set(q) <= S
        assert len(q) == len(set(q)) == length and q[0] == v
        assert all(t in A[s] for s, t in zip(q, q[1:]))
    return tails


def example(c, b, turns, n):
    D = b+c-1
    U = set(range(2*D))
    # Reverse one or three vertex-disjoint directed triangles. This preserves
    # all degrees and creates a directed triangle among the full-output points.
    A = {v: {w for w in U if 0 < (w-v) % (2*D+1) <= D} for v in U}
    for a in range(1, turns+1):
        u, v, w = a, D-a, D+a+1
        for s,t in ((u,v),(v,w),(w,u)):
            assert t in A[s] and s not in A[t]
            A[s].remove(t)
            A[t].add(s)
    assert all((i in A[j]) != (j in A[i]) for i,j in combinations(sorted(U),2))
    # Every vertex of U has its own directed prefix of length n, with every
    # prefix vertex pointing to the corresponding member of U. The first
    # 2D+4 elements of F point to all prefixes. Only f can point into U.
    F = set(range(2*D,4*D+6))
    f = min(F)
    chain = {v: list(range(4*D+6+n*v,4*D+6+n*(v+1))) for v in U}
    prefixes = {p for seq in chain.values() for p in seq}
    for v in F:
        A[v] = {w for w in F if w < v}
        if v < f+2*D+4:
            A[v].update(prefixes)
    if n == 5:
        A[f].update(U)
    for v, seq in chain.items():
        for h, p in enumerate(seq):
            A[p] = {v} | set(seq[h+1:h+2])
    V = U | prefixes | F
    I = {v: set() for v in V}
    colour = {v: v-f for v in F} | {v: v+1 for v in U}
    for seq in chain.values():
        for h,p in enumerate(seq):
            colour[p] = 2*D+4+h%2
    for v in V:
        for w in A[v]:
            assert v not in A[w] and colour[v] != colour[w]
            I[w].add(v)
    assert set(colour.values()) == set(range(2*D+6))
    assert all(v in A[w] or w in A[v] for v,w in combinations(sorted(F),2))
    assert all(len(I[v])+len(A[v]) >= 2*D+5 for v in V)
    assert all((len(A[v]) > D) == (v in F) for v in V)
    X = {v for v in U if len(A[v]) == D}
    assert X == set(range(D)) and 2 in A[1] and D-1 in A[2] and 1 in A[D-1]
    assert len(U) == 2*len(X) == 2*D
    assert sum(2*(D-len(A[v]))+len(A[v]-U) for v in U) == len(U)
    assert all(len(I[v] & U)+len(A[v]) == 2*D-1 for v in U)
    assert any(len(I[v] & (U-X)) >= min(b-2,c-3) for v in X)
    T = set(X)
    while T:
        v = min(T, key=lambda t:(len(I[t]&T),t))
        assert len(I[v]&T) < max(c+1,b+2)
        T.remove(v)
    # Positive ranks increase along each chain. All n ranks enter each
    # designated v. Adding its F-load gives exactly six, so promotion fails.
    for v, seq in chain.items():
        assert n+len(I[v]&F) == 6 and set(seq) == I[v]&prefixes
        for h,p in enumerate(seq):
            assert len(I[p]&F) >= 2 and I[p]-F == set(seq[max(0,h-1):h])
    x = 0
    assert x in X and len(I[x]&U) == D-1
    rich = {u for u in U-{x} if len(A[u]&U) >= D-4}
    assert all(any(y in I[t] for y in rich-{t}) for t in X)
    assert all(any(len(A[y]&A[t]&U) >= 4 for y in rich-{t}) for t in X)
    if n == 5:
        # A rich predecessor of x may fail even the one-common-neighbour test.
        wrong = D+1
        assert wrong in rich and x in A[wrong] and not A[wrong]&A[x]&U
        put('BS-limite',c,b,turns,0,'contraexemplo',f'x={x} z={wrong} comuns=0')
        z = min((u for u in rich if len(A[x]&A[u]&U) >= 4),
                key=lambda u:(len(A[x]&A[u]&U),u))
        candidates = A[x]&A[z]&U
    else:
        z = min(rich & I[x])
        candidates = A[x]&U
    W = U-{x,z}
    q = [x]
    if c > n+1:
        tails = paths(W, D-3, c-n-1, A, I)
        assert len(W-tails.keys()) <= 3
        q += tails[min(candidates & tails.keys())]
    P = chain[x]+q
    assert len(P) == len(set(P)) == c and z not in P and P[6] in A[z]
    assert len(A[z]&U-set(P)) >= b and len(A[f]-set(P)) >= b
    for i in range(1,7):
        j = 1+(i-1)%(b-1)
        # Both private lists use the same spine. The first parent can choose
        # outside U, the second inside U. Restore the first point last.
        leaves = sorted(A[f]-U-set(P))[:j]+sorted((A[z]&U)-set(P))[0:b-j]
        root = min(I[P[0]]-set(P)-{z,f}-set(leaves))
        copy = [root]+P+[f,z]+leaves
        E = ([(k,k+1) for k in range(c)]+[(c+1,i),(c+2,7)]
             +[(c+1+(h>=j),c+3+h) for h in range(b)])
        assert len(copy) == len(set(copy)) == c+3+b and len(E) == len(copy)-1
        assert all(copy[t] in A[copy[s]] for s,t in E)
        put(f'BS-p{n}t{turns}',c,b,i,j,'copia',' '.join(map(str,copy)))


for c in (7,8,18):
    for b in (2,3,8):
        for turns in (1,3):
            for n in (5,6):
                example(c,b,turns,n)
data = buf.getvalue().encode()
assert len(seen) == 234
if len(sys.argv) == 2:
    Path(sys.argv[1]).write_bytes(data)
else:
    assert Path(__file__).with_name('sample_BS.csv').read_bytes() == data
print(dict(counts),sum(counts.values()))
