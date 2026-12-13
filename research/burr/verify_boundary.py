"""BURR-P01.1. Sharpness with a fixed third parent and a pure overlap deficit.

This is a written argument with finite checks. Boundary.lean (corrected version)
proves the upper bound, a sharp example for the residual theorem, and the
single-clique trap separately. The two-clique construction here combines
sharpness and a unit deficit in a vertex-critical host.

Take r >= s >= 1, m = r+s, k = m+4, q = 2k-2. The oriented tree has a
path t -> c -> x -> y, r leaves out of x, and s leaves into y. Only t and c
are fixed. Take the q-vertex tournament of BurrBoundary.Trap with c = 0,
t = q-1, initial x = 1, y = 2, B = {2,...,m+1}. Let u = m+2.
In another K_q sharing only c, take v distinct from c, and choose 2r+1
vertices Z avoiding c and v. Give Z the regular cyclic orientation. Direct
all other edges touching Z into Z. Make c lose to every vertex outside Z
in this second clique. Remove cu and cv and add u -> v.

Why the underlying graph is q-critical:
* With q-1 colours each K_q minus an edge forces the endpoints of its
  missing edge to agree, forcing u and v to agree despite uv.
* Delete c and colour the two (q-1)-cliques with different colours on
  u,v. Delete any other vertex and make the intact side share one colour
  on its missing pair. Give the surviving vertices of the damaged side
  distinct colours, with the prescribed colour on c. Thus every vertex
  deletion is (q-1)-colourable and q colours suffice before deletion.

With t,c fixed, the possible tails x are 1 and Z. Each z in Z has exactly
r outgoing neighbours, too few to host both y and the r leaves. Vertex 1
beats exactly B. For every y in B the two leaf sets are confined to B-{y},
and for y=2 both equal that set, a unit Hall deficit with adequate separate
capacities. The compatible graph is a star and the clique on Z with isolates,
hence its chromatic number is 2r+1. This matches the upper bound of
blockedColour. Reversing all arcs exchanges the larger leaf class.
Moving c to 1, x to 2 and y to m+2 with t unchanged works as in Trap.released.
Therefore this is a counterexample to unconditional local repair only.

Run with Python 3.11+. The script prints totals. Supply a filename to save
one row per host as JSON. It uses no external packages.
"""
import json
from itertools import combinations

def test(r,s,joined):
    m=r+s
    k=m+4
    q=2*k-2
    assert q==2*m+6
    t=q-1
    u,v=m+2,q
    Z=set(range(q+1,q+2*r+2))
    a=set(range(q))
    b={0}|set(range(q,2*q-1))
    D=(a|b if joined else a)
    out=[set() for _ in D]
    inn=[set() for _ in D]
    def add(i,j):
        assert i!=j and j not in out[i] and i not in out[j]
        out[i].add(j)
        inn[j].add(i)
    for i,j in combinations(sorted(a),2):
        if joined and i==0 and j==u: continue
        fwd=((i==0 and j==1) or (i==1 and j<=m+1) or (2<=i<=m+1 and j>m+1))
        add(i,j) if fwd else add(j,i)
    if joined:
        for i,j in combinations(sorted(b),2):
            if i==0 and j==v: continue
            if i in Z and j in Z: fwd=j-i<=r
            elif j in Z: fwd=True
            elif i in Z: fwd=False
            else: fwd=False
            add(i,j) if fwd else add(j,i)
        add(u,v)
        # Each deletion admits a (q-1)-colouring. For the intact graph
        # q-1 colours on each K_q minus an edge force u=0=v, contradicting uv.
        assert out[0]=={1}|Z
        assert all(out[z]<=Z and len(out[z])==r for z in Z)
        for side,w in [(a,u),(b,v)]:
            assert all((j in out[i] or i in out[j]) == ({i,j}!={0,w}) for i,j in combinations(side,2))
        assert v in out[u]
        for erased in D:
            col={}
            if erased==0:
                for side,w,idx in [(a,u,0),(b,v,1)]:
                    col[w]=idx
                    col.update(zip(sorted(side-{0,w}),sorted(set(range(q-1))-{idx})))
            else:
                col[0]=0
                for side,w in [(a,u),(b,v)]:
                    if erased in side:
                        col.update(zip(sorted(side-{0,erased}),range(1,q-1)))
                    else:
                        col[w]=0
                        col.update(zip(sorted(side-{0,w}),range(1,q-1)))
            assert set(col)==D-{erased} and max(col.values())<q-1
            assert all(col[i]!=col[j] for i in col for j in out[i] if j!=erased)
    assert min(len(out[i]|inn[i]) for i in D)==q-1
    S=D-{0,t}
    def ok(x,y):
        L=out[x]&S-{y}
        R=inn[y]&S-{x}
        return len(L)>=r and len(R)>=s and len(L|R)>=m
    assert 0 in out[t] and 1 in out[0] and 2 in out[1]
    assert out[1]&S-{2} == inn[2]&S-{1} == set(range(3,m+2))
    pairs=[(x,y) for x in out[0]&S for y in out[x]&S]
    assert all(not ok(x,y) for x,y in pairs)
    # Move c only among exterior images. Keep its leaf t. Both centres move too.
    pool=set(range(m+3,t))
    assert 1 in out[t] and 2 in out[1] and m+2 in out[2]
    assert len(pool)==m+2 and pool<=out[2]&inn[m+2] and not pool&{1,t,2,m+2}
    return dict(r=r,s=s,joined=joined,k=k,n=len(D),chi=q,pairs=len(pairs),deficit=1,
                repair=False,release=True,chi_allowed=2*r+1 if joined else 2)

if __name__=='__main__':
    rows=[test(r,s,False) for r in range(1,33) for s in range(1,33)]
    rows.extend(test(r,s,True) for r in range(1,13) for s in range(1,r+1))
    print(len(rows),sum(row['pairs'] for row in rows),max(row['n'] for row in rows))
    import sys
    if len(sys.argv)>1:
        with open(sys.argv[1],"w") as file: json.dump(rows,file)
