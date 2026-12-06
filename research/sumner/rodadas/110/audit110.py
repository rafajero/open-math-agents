"""Direct checks on the tight example and a family of two-fork trees."""
from itertools import combinations


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def setup(n, arcs):
    out = [0] * n
    inc = [0] * n
    for x, y in arcs:
        out[x] |= 1 << y
        inc[y] |= 1 << x
    return out, inc


def component(i, vertices, adj):
    found = added = 1 << i
    while added:
        neighbors = 0
        for j in members(added):
            neighbors |= adj[j]
        added = neighbors & vertices & ~found
        found |= added
    return found


def heart(out, inc):
    n = len(out)
    adj = [x | y for x, y in zip(out, inc)]
    for group in combinations(range(n), 4):
        H = sum(1 << j for j in group)
        if component(group[0], H, adj) != H:
            continue
        rest = ((1 << n) - 1) ^ H
        while rest:
            C = component(next(members(rest)), rest, adj)
            if not (all(out[j].bit_count() == 1 for j in members(C)) or
                    all(inc[j].bit_count() == 1 for j in members(C))):
                break
            rest ^= C
        if not rest:
            return True
    return False


def fits(vertices, out, inc, extra):
    # The eighth host vertex loses to colour zero only. Other arcs into or
    # out of that site are intentionally absent from this sufficient test.
    host = [sum(1 << ((j + k) % 7) for k in [1, 2, 4]) for j in range(7)]
    if extra:
        host[0] |= 128
        host.append(0)
    order = sorted(vertices, key=lambda x: -(out[x] | inc[x]).bit_count())
    used = {}

    def visit(i, free):
        if i == len(order):
            return True
        x = order[i]
        for c in members(free):
            if c == 7 and not (out[x] == 0 and inc[x].bit_count() == 1
                               and next(members(inc[x])) in vertices):
                continue
            if any((out[x] >> y & 1 and not (host[c] >> d & 1)) or
                   (inc[x] >> y & 1 and not (host[d] >> c & 1))
                   for y, d in used.items()):
                continue
            used[x] = c
            if visit(i + 1, free ^ (1 << c)):
                return True
            del used[x]
        return False
    return visit(0, (1 << len(host)) - 1)


def blocks(out, inc, size):
    for vertices in combinations(range(len(out)), size):
        mask = sum(1 << j for j in vertices)
        if any(out[j] & ~mask for j in vertices) or not any(out[j] for j in vertices):
            continue
        if fits(vertices, out, inc, size == 8):
            return True
    return False


def arms(leaves, a, b):
    # c, sink leaves, u, unit predecessor x, binary fork f.
    u, x, f = leaves+1, leaves+2, leaves+3
    arcs = [(0, j) for j in range(1, leaves+1)] + [(x, u)]
    new = f+1
    for length, target in [(a, u), (b, 0)]:
        path = [f, *range(new, new+length-1), target]
        new += length-1
        arcs.extend(zip(path, path[1:]))
    arcs.extend([(new, 0), (new+1, f), (new+2, f)])
    return setup(new+3, arcs)


if __name__ == '__main__':
    from collections import Counter
    results = Counter()
    for l in (3, 4):
        for a in (1, 2, 3):
            for b in (1, 2, 3):
                out, inc = arms(l, a, b)
                h = heart(out, inc)
                seven = blocks(out, inc, 7)
                eight = not (h or seven) and blocks(out, inc, 8)
                assert h or seven or eight, (l, a, b)
                results['heart' if h else 'seven' if seven else 'eight'] += 1
                if (l, a, b) == (4, 1, 3):
                    assert len(out) == 13 and not h and not seven and eight
                    print('13 vertices: four-heart absent, terminal Paley7 absent, protected eight verified')
    print('18 two-fork profiles:', dict(results))
