"""Check the construction on tournaments and on a clique joined to a 5-cycle."""
from itertools import combinations
from json import dumps
from random import Random


def host(chromatic, seed, use_cycle):
    size = chromatic + (2 if use_cycle else 0)
    arcs = [set() for _ in range(size)]
    rng = Random(seed)
    for x, y in combinations(range(size), 2):
        if use_cycle and y < 5 and y - x not in (1, 4):
            continue
        if rng.getrandbits(1):
            x, y = y, x
        arcs[x].add(y)
    return arcs


def copy(arcs, incoming, outgoing):
    vertices = range(len(arcs))
    for source in vertices:
        predecessors = {x for x in vertices if source in arcs[x]}
        if len(predecessors) < incoming + 1 or len(arcs[source]) < outgoing + 1:
            continue
        for middle in sorted(arcs[source]):
            if len(arcs[middle]) < outgoing + 1:
                continue
            for sink in sorted(arcs[middle]):
                if sink == source:
                    continue
                successors = arcs[source] - {middle, sink}
                if len(successors) >= outgoing:
                    goals = sorted(successors)[:outgoing]
                    leaves = sorted(predecessors - {sink})[:incoming]
                    copies = [source, middle, sink, *goals, *leaves]
                    assert len(set(copies)) == 3 + incoming + outgoing
                    assert all(source in arcs[x] for x in leaves)
                    return [source, middle, sink, goals, leaves]
    raise AssertionError("The coloring certificate did not yield a copy")


if __name__ == '__main__':
    for d in range(9):
        for b in range(1, 7):
            for seed in range(40):
                case = 'cycle-join' if seed % 2 else 'tournament'
                result = copy(host(2 * (3 + d + b) - 2, seed, bool(seed % 2)), d, b)
                print(dumps([case, f'{d}-{b}-{seed}', result]))
