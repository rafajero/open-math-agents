"""Finite diagnostics for Burr L13-U. The unbounded positive results are proved in Lean."""
from collections import Counter
from itertools import combinations, product


def fee(t):
    return t + int(t >= 3)


def diagnostics():
    # The index i is below r. H is its rank, t its cut. Maximize the
    # possible number of earlier and later senders separately.
    for r in range(3, 21):
        b = r+1
        for t in range(r+3):
            special = 1 + max(0, r-t)
            assert 2*special + fee(t) <= 2*b
            yield 1, "special", [r,t], [special,fee(t)]
            for i in range(r):
                for H in range(max(i,t)+1,2*r+5):
                    earlier = min(max(0,i-1), max(0,min(r,H-1)-t))
                    senders = earlier + 2 + (r-H if H < r else 0)
                    bill = 2*senders + fee(t)
                    slack = 2*b-bill
                    assert slack >= -2
                    if t <= r or (r >= 4 and t <= r+1):
                        assert slack >= 0
                    yield 2, "ordinary", [r,i,H,t], [earlier,senders,slack]

    # Check high-rank color rules for every orientation with optional
    # missing edges on four vertices of distinct consecutive high ranks.
    ranks = range(1,5)
    pairs = list(combinations(ranks,2))
    for flags in product(range(3), repeat=len(pairs)):
        arcs = {(a,b) if v==1 else (b,a) for (a,b),v in zip(pairs,flags) if v}
        maximal = {v for v in ranks if all(z<=v for z,y in arcs if y==v)}
        ready = {v for a,v in arcs if a>v or a in maximal}
        colors = {v:(1+(v-1)%2 if v in ready else 0) for v in ranks}
        # A nonconsecutive arc from a ready vertex gives a pair when
        # the target of rank one less is added as required by Stage.
        fork = any(x in ready and y+1 != x for x,y in arcs)
        proper = all(colors[x]!=colors[y] for x,y in arcs)
        assert fork or proper
        yield 3, "colors", list(flags), [fork,proper]

    # Compare the disjunction used in fit with the source trimming rule.
    # The final bit is w. Earlier results at r=1,2 are separate.
    for r in range(3,10):
        for a in range(4):
            c = r+1+a
            for mask in range(1 << (c+1)):
                occupied = bool(mask & (1 << (c-1)))
                valid = r==3 or a<=1 or (a==2 and not occupied)
                case = ("source" if a==0 else "three" if r==3 else
                        "inside" if a==1 and occupied else
                        "trim" if a<=2 and not occupied else "outside")
                assert valid == (case != "outside")
                if case=="trim":
                    assert c-1 in (r+1,r+2)
                    support = {i for i in range(c+1) if mask & (1<<i)}
                    assert c-1 not in support
                    smaller = {c-1 if i==c else i for i in support} | {c-2}
                    assert c-2 in smaller and max(smaller)<c
                yield 4, "support", [r,a,mask], [case]

    # Local counterexample to just asking for two consecutive Parents.
    # Positive ranks 1,...,r+3. Add m+1 private incoming sources of
    # rank zero to every positive vertex to ensure the Stage inequalities.
    for r in range(4,68):
        y,x,a,w = r,r+1,r+2,r+3
        m = r+3
        high = set(range(1,w+1))
        edges = {(i,i-1) for i in range(2,w+1)} | {(x,w)}
        assert not any((v,u) in edges for u,v in edges)
        assert all((i,i-1) in edges for i in high if i>1)
        assert 2*(m+1) + fee(0) >= 2*m+1
        assert all(fee(t) <= 2*m for t in high)  # zero-rank sources have indegree zero
        assert (x,y) in edges and (x,w) in edges and r<=y<x<a<w
        parents = lambda v: {z for z,u in edges if u==v and r<z}
        assert parents(x)=={a} and parents(a)=={w}
        assert not (parents(a)-{w})
        yield 5, "cycle", [r,m], [x,y,a,w]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    counts = Counter(name for _,name,_,_ in diagnostics())
    print(dict(counts), sum(counts.values()))
