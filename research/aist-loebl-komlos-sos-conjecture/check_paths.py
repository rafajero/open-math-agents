"""Independent checks for Paths.md. Python 3, standard library."""
import argparse
import json
from itertools import combinations


def add(G, x, y):
    assert x != y and y not in G[x]
    G[x].add(y)
    G[y].add(x)


def delete(G, x, y):
    G[x].remove(y)
    G[y].remove(x)


def example(d, profile):
    # Balanced spiders at equality 2g=a+2, outside the earlier L309 range.
    g = d+2 if profile < 4 else d+3 if profile == 4 else (3*d+2)//2
    a = g+d if profile == 4 else g+3 if profile == 5 else g+d
    b = a-1 if profile == 4 else g+d
    k = a+b-1
    dl = d-1 if profile == 4 else d
    assert max(a,b)-g == d and k >= 4*d+3
    lengths = [
        [4]*d+[2, 1],
        [4]*(d-1)+[3, 2, 2],
        [2*d+2]+[2]*d+[1],
        [2*(d-d//2)+2, 2*(d//2)+2]+[2]*(d-1)+[1],
        [4]*(d-1)+[2]*4,
        [4]*2+[3]*(d-2)+[2]*(g-d),
    ][profile]
    r = sum(t >= 3 for t in lengths)
    assert sum(lengths) == k and len(lengths) == g
    assert sum(t//2 for t in lengths)+1 == a
    assert g <= min(a,b)-3
    if profile < 4:
        assert 2*g == a+2 and 5*g < 4*a-1
    assert 3*sum(t-1 for t in lengths[:r])+r > k+3
    T = []
    new = 1
    for t in lengths:
        T.append([0]+list(range(new, new+t)))
        new += t

    h = 4*max(a,b)
    base = 2*d+2
    cross = k-base
    H, L = set(range(h)), set(range(h, 2*h))
    G = [set() for _ in range(2*h)]
    for i in range(h):
        for j in range(1, base//2+1):
            add(G, i, (i+j)%h)
        for j in range(cross):
            add(G, i, h+(i+j)%h)
    for j in range(cross-dl):
        y = base//2+1+j
        add(G, 0, y)
        delete(G, 0, h+dl+j)
        delete(G, y, h+y+cross-1)
    assert {x for x in H | L if len(G[x]) >= k} == H
    assert 2*len(H) == len(G) and all(len(G[x]) == k for x in H)
    assert len(G[0] & L) == dl
    assert min(len(G[x] & H) for x in H) == base
    assert sum(abs(cross-len(G[y] & H)) for y in L) == 2*(cross-dl)

    J = 0 if d == 3 else 1 if d <= 6 else 3 if d <= 14 else 5
    z = max(0, J-(d-r)-(d-dl))
    f = {0: 0}
    used = {0}
    leaves = []
    calls = []

    def place(i, y):
        assert i not in f and y not in used
        f[i] = y
        used.add(y)

    def append(i, prefix, path):
        # path lists new images after prefix edges of leg i.
        assert prefix+len(path) == lengths[i]
        start = f[T[i][prefix]]
        assert all(v in G[u] for u, v in zip([start]+path, path))
        if path[-2] in H:
            path.pop()
            leaves.append(T[i][-2:])
        else:
            y = path[-3] if len(path) >= 3 else start
            high = (G[y] & H)-used-set(path[:-2])
            if high:
                path[-2:] = [min(high)]
                leaves.append(T[i][-2:])
        for j, y in enumerate(path, prefix+1):
            place(T[i][j], y)

    for i in range(z):
        assert lengths[i] >= 3
        y = h+i+1
        assert y in G[0] and i+1 in G[y]
        place(T[i][1], y)
        place(T[i][2], i+1)
    for i in range(z):
        if lengths[i] == 3:
            leaves.append(T[i][-2:])
            continue
        # These hosts always allow direct high steps for the reserved suffix.
        path = []
        x = f[T[i][2]]
        for j in range(lengths[i]-2):
            if j < lengths[i]-3:
                assert 3*len(H & used)+len(L & used)+3*j <= k+2
            x = min((G[x] & H)-used-set(path))
            path.append(x)
        append(i, 2, path)
    P = sum(n-1 for n in lengths[:z])
    for i in range(z, r):
        t = lengths[i]-2
        A = len(used & H)-1
        R = len((G[0] & H)-used)
        D = min(len(G[y]-used) for y in H-used)
        assert A <= P-z and D >= k-1-P and R >= k-d-P+z
        assert (D-2*t+1)*((R+t-1)//t) > 2*A+1
        calls.append([t, P, A, D, R])
        # Depth-first search from the center. No edges inside L.
        seen = set(used)
        def search(x, length):
            if length == 0:
                return []
            for y in sorted(G[x]-seen, reverse=True):
                if x == 0 and y in L:
                    continue
                seen.add(y)
                ans = search(y, length-1)
                if ans is not None:
                    return [y]+ans
            return None
        path = search(0, t+2)
        assert path is not None
        append(i, 0, path)
        P += t+1
        assert len(used & H)-1 <= P-z
        assert all(len(G[y]-used) >= k-1-P for y in H-used)
    for path in T[r:]:
        if len(path) == 3:
            place(path[1], min((G[0] & H)-used))
        leaves.append(path[-2:])
    for x, y in leaves:
        assert f[x] in H
        place(y, min(G[f[x]]-used))
    edges = [(x, y) for path in T for x, y in zip(path, path[1:])]
    assert len(used) == len(f) == k+1 and len(edges) == k
    assert all(f[y] in G[f[x]] for x, y in edges)
    assert sum(len(path)-2 for path in T)+1 == min(a,b)+d
    return dict(kind='paths', d=d, profile=profile, k=k, a=min(a,b), b=max(a,b), n=2*h, m=min(a,b)+d,
                leaves=g, lengths=lengths, reserved=z, dfs=calls, T=edges,
                f=[f[i] for i in range(k+1)])


def small():
    # Exhaustive designated H and L. The path lemma only uses expansion (1).
    H = {0, 1, 2}
    L = {3, 4}
    N = H | L
    edges = [(x, y) for x, y in combinations(range(5), 2) if x in H]
    sets = [{x for x in N if s >> x & 1} for s in range(32)]
    for mask in range(1 << len(edges)):
        G = [set() for _ in N]
        for j, (x, y) in enumerate(edges):
            if mask >> j & 1:
                add(G, x, y)
        expand = all(len(S) < 2*len(H & (S | set.union(*(G[x] for x in S))))
                     for S in sets[1:-1])
        checks = 0
        if expand:
            for used in sets:
                if 0 not in used:
                    continue
                R = len((G[0] & H)-used)
                if R == 0:
                    continue
                A = len(H & used)-1
                D = min(len(G[y]-used) for y in H-used)
                def path(x, j, taken):
                    if not j:
                        return True
                    return any(path(y, j-1, taken | {y}) for y in G[x]-taken
                               if x or y in H)
                for t in range(1, 4):
                    if (D-2*t+1)*((R+t-1)//t) > 2*A+1:
                        checks += 1
                        assert path(0, t+2, used)
        yield dict(kind='paths_profile', mask=mask, expansion=expand, checks=checks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--jsonl')
    args = parser.parse_args()
    cases = [example(d, j) for d in range(3, 27) for j in range(4 if d==3 else 6)]
    profiles = list(small())
    if args.jsonl:
        with open(args.jsonl, 'w') as out:
            for item in cases+profiles:
                print(json.dumps(item), file=out)
    print('copies', len(cases), 'm=b+3', sum(c['m'] == c['b']+3 for c in cases),
          'reserved contacts', sum(c['reserved'] for c in cases),
          'searches', sum(len(c['dfs']) for c in cases))
    print('profiles', len(profiles), 'expansion', sum(p['expansion'] for p in profiles),
          'path checks', sum(p['checks'] for p in profiles))
