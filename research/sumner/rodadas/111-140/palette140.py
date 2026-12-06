from itertools import product, permutations
from pathlib import Path
from collections import Counter
import csv

def markings():
    """Enumerate admissible ordered port tables on the seven-vertex forest catalog."""
    path = Path(__file__).resolve().parents[1] / '103/forests.tsv'
    perms7 = list(permutations(range(7)))
    for arcs, certificate, _ in list(csv.reader(path.open(), delimiter='\t'))[1:]:
        if not certificate.strip():
            continue
        edges = [tuple(map(int, e.split('>'))) for e in arcs.split()]
        components = [{i} for i in range(7)]
        for x, y in edges:
            u = next((u for u in components if x in u))
            v = next((u for u in components if y in u))
            components.remove(v)
            u.update(v)
        if sum((len(c) == 1 for c in components)) > 1:
            continue
        embeddings = [p for p in perms7 if all(((p[y] - p[x]) % 7 in (1, 2, 4) for x, y in edges))]
        for ports in product(*components):
            if sum((not any((x == v for x, y in edges)) and int(v in ports) + sum((y == v for x, y in edges)) == 1 for v in range(7))) > 1:
                continue
            yield (arcs, ports, tuple(sorted({tuple((p[x] for x in ports)) for p in embeddings})))

def first_uncolorable_lists(tuples, lists):
    """Return one impossible list assignment or None. Bitsets index possible colour tuples."""
    p = len(tuples[0])
    options = tuple(sorted(lists))
    ok = [[sum((1 << j for j, tup in enumerate(tuples) if s >> tup[i] & 1)) for s in options] for i in range(p)]

    def walk(i, alive):
        if i == p:
            return () if not alive else None
        for s, mask in zip(options, ok[i]):
            res = walk(i + 1, alive & mask)
            if res is not None:
                return (s,) + res
    return walk(0, (1 << len(tuples)) - 1)
moves = [[(a * i + b) % 7 for i in range(7)] for a in (1, 2, 4) for b in range(7)]

def step(color, s):
    return sum((1 << i for i, m in enumerate(moves) if s >> m[color] & 1))
from functools import lru_cache
ALL = (1 << 21) - 1

@lru_cache(None)
def supports_demands(s, t, k):
    """Check all requests on two host rows, including demands for the same target colour."""
    opts = [step(x, r) for r in (s, t) for x in range(7)]

    def blocked(i, left, r):
        if r == 0:
            return True
        if left == 0:
            return False
        return any((blocked(j + 1, left - 1, r & opts[j]) for j in range(i, len(opts))))
    return not blocked(0, k, ALL)
from itertools import combinations, permutations, product
from functools import lru_cache

def acyclic(rows):
    """Union-find on the four sinks and three predecessors."""
    ed = [(i + 4, y) for i, r in enumerate(rows) for y in range(4) if r >> y & 1]
    seen = list(range(7))

    def root(a):
        while a != seen[a]:
            a = seen[a]
        return a
    for a, b in ed:
        a, b = (root(a), root(b))
        if a == b:
            return False
        seen[a] = b
    return True
perms = [a for a in permutations(range(7)) if a[0] == 0]

def pal(x, y):
    return (y - x) % 7 in (1, 2, 4)

@lru_cache(None)
def fits(rows):
    """Translation symmetry permits fixing the first sink at colour zero."""
    return any((all((all((not s >> j & 1 or pal(p[i + 4], p[j]) for j in range(4))) for i, s in enumerate(rows))) for p in perms))

def main():
    from itertools import combinations_with_replacement
    rows = [s for s in range(128) if all((s & r != 0 for r in (22, 44, 88, 49, 98, 69, 11)))]
    size4 = [s for s in rows if s.bit_count() == 4]
    size5 = [s for s in rows if s.bit_count() == 5]
    size6 = [s for s in rows if s.bit_count() == 6]
    assert all((any((z & s == z for z in size4)) for s in rows if s.bit_count() >= 4))
    assert all((any((z & s == z for z in size5)) for s in rows if s.bit_count() >= 5))
    catalog = Counter((t for _, _, t in markings()))
    print('markings', sum(catalog.values()), 'ordered tables', len(catalog))
    failed = []
    for t in catalog:
        assert first_uncolorable_lists(t, size5) is None
        f = first_uncolorable_lists(t, size4)
        if f:
            failed.append((t, f))
    assert len(failed) == 1 and failed[0][1] == (15, 43, 45)
    for t, _ in failed:
        assert all((first_uncolorable_lists(t, [s] + size6) is None for s in size4))
    print('lists of 4: one failing ordered table, example', failed[0][1])
    print('21 lists of size 5 work independently; one shared list of 4 plus lists of 6 works')
    profiles = Counter()
    for r in combinations_with_replacement(range(1, 16), 3):
        if max((x.bit_count() for x in r)) > 2 or sum((x.bit_count() for x in r)) > 5 or (not acyclic(r)):
            continue
        assert fits(r)
        profiles[tuple(sorted((s.bit_count() for s in r)))] += 1
    print('four sinks: acyclic row patterns', dict(profiles))
    assert all((supports_demands(s, t, 4) for s in size6 for t in size5 + size6))
    assert all((supports_demands(s, s, 4) for s in size5))
    deg = [sum((not supports_demands(s, t, 4) for t in size5)) for s in size5]
    assert max(deg) == 2
    print('two-site/4-edge test: cost-one plus cost at most two always works; bad graph degrees', sorted(set(deg)))
if __name__ == '__main__':
    main()
