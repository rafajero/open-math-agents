"""Check orbital-free structural counts for representative trees in the family."""
from collections import defaultdict
from itertools import product
import json


def tree(d, h):
    arcs = [(0, 1), (2, 1), (2, 3), (4, 3)]
    vertex = 5

    def attach(parent, outgoing):
        nonlocal vertex
        v = vertex
        vertex += 1
        arcs.append((parent, v) if outgoing else (v, parent))
        return v

    for center in range(5):
        tip = center
        for _ in range(d):
            tip = attach(tip, True)
        for _ in range(2):
            attach(tip, False)
        for _ in range(h):
            attach(tip, True)
    for center in (0, 4):
        for _ in range(h):
            attach(center, False)
        cherry = attach(center, False)
        attach(cherry, False)
        attach(cherry, False)

    return vertex, arcs


def direct_min(n, arcs):
    neighbors = defaultdict(list)
    outgoing = set(arcs)
    for u, v in arcs:
        neighbors[u].append(v)
        neighbors[v].append(u)
    minimum = n
    for root in range(n):
        active = 0
        extra = 0
        leaves = 0
        pending = [(root, -1, True)]
        while pending:
            parent, previous, inside = pending.pop()
            indeg = 0
            outdeg = 0
            for child in neighbors[parent]:
                if child == previous:
                    continue
                incoming = (child, parent) in outgoing
                indeg += incoming
                outdeg += not incoming
                pending.append((child, parent, inside and incoming))
            active += outdeg > 0
            if inside:
                leaves += indeg == 0
            else:
                extra += max(0, indeg - 1)
        minimum = min(minimum, leaves + 2 * extra - active)
    return minimum


def summarize(d, h):
    n, arcs = tree(d, h)
    indeg, outdeg = [0] * n, [0] * n
    for u, v in arcs:
        indeg[v] += 1
        outdeg[u] += 1
    leaves = sum(i + o == 1 for i, o in zip(indeg, outdeg))
    forced_core = sum(i >= 2 and o >= 2 for i, o in zip(indeg, outdeg))
    direct = direct_min(n, arcs)
    reverse = direct_min(n, [(v, u) for u, v in arcs])
    g_left = 3 if d == 1 else 0
    block_margin = 4 + 5 * (d + 1) + g_left - (7 + 2 * 5)
    assert n == 21 + 5 * d + 7 * h and len(arcs) == n - 1
    assert leaves == 14 + 7 * h and n + 4 <= 3 * leaves and forced_core >= 5
    assert direct > 0 and reverse > 0
    assert block_margin >= 0 and (block_margin > 0 or (7 - 5) % 2 == 0)
    return dict(d=d, h=h, n=n, leaves=leaves, forced_core=forced_core,
                direct_deficit=direct, reverse_deficit=reverse, block_margin=block_margin)


if __name__ == "__main__":
    for d, offset in product(range(1, 9), (10, 11, 14)):
        print(json.dumps(summarize(d, 3 * d + offset)))
