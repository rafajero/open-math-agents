"""Compare R19 windows on identical supports, then test the three-prime threshold."""
from itertools import combinations, product
from math import isqrt


def windows_win(left, right):
    # Four synchronous slots, right in the reverse order used in R19.
    diag = [{i for i in left if h + 1 - i in right} for h in range(5)]
    for h, row in enumerate(diag):
        for d in (1, 2):
            if h in (2 - d, 2, 2 + d) and any(i + d in row for i in row):
                return True
    return any(3 - i in right and
               any(abs(j-i) == d for j in left) and
               any(abs(j-(3-i)) == 3-d for j in right)
               for i in left for d in (1, 2))


def compare(anchors):
    left = {i + j for i in anchors for j in (0, 1)}
    universe = sorted({i + j for i in left for j in range(-2, 3)})
    graph, old = set(), set()
    for u, v in combinations(universe, 2):
        if v-u <= 2 and (u in left or v in left):
            graph.add((u, v))
        for b in range(v-3, u+1):
            l = {t-b for t in left if b <= t <= b+3}
            r = {3-(t-b) for t in (u, v)}
            if windows_win(l, r):
                old.add((u, v))
                break
    assert graph == old, (anchors, graph ^ old)
    pos = {u: k for k, u in enumerate(universe)}
    edges = [(1 << pos[u]) | (1 << pos[v]) for u, v in graph]
    masks = [sum(1 << pos[t] for t in range(a-2, a+4)) for a in anchors]
    joint = separate = 0
    for x in range(1 << len(pos)):
        c = x.bit_count()
        if c > separate and all((x & m).bit_count() <= 4 for m in masks):
            separate = c
        if c > joint and not any(x & e == e for e in edges):
            joint = c
    return (len(universe), separate, joint)


def sieve(limit):
    prime = bytearray([1]) * (limit+1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    return prime


def center6(n, prime):
    for k in (n-3, n, n+3):
        for p in range(2, k-5):
            if prime[p] and prime[p+6] and prime[2*k-p] and prime[2*k-p-6]:
                return True
    return False


def scan(bound):
    prime = sieve(2*bound+40)
    starts = [a for a in range(6, bound) if prime[a] and prime[a+6] and prime[a+12]]
    missed, first = [], None
    for n in range(305, bound+1, 5):
        for a in starts:
            y = 2*n-a-24
            if y < a+12:
                break
            hits = [y+6*i for i in range(7) if prime[y+6*i]]
            if len(hits) >= 3:
                if first is None:
                    first = (n, a, hits)
                break
        else:
            missed.append(n)
            continue
        if y < a+12:
            missed.append(n)
    return first, missed, [n for n in missed if not center6(n, prime)]


if __name__ == '__main__':
    for size in (2, 3):
        for gaps in product(range(1, 6), repeat=size-1):
            anchors = [0]
            for g in gaps:
                anchors.append(anchors[-1]+g)
            print(anchors, compare(anchors))
    first, misses, exceptional = scan(22000)
    print('first', first, 'misses', misses, 'misses in E6', exceptional)


def pure_scan(bound):
    limit = 2*bound+24
    prime = sieve(limit)

    def neighbor(v, d):
        return (v >= d and prime[v-d]) or (v+d <= limit and prime[v+d])

    pool = {0: [], 1: []}
    pure12 = bytearray(limit+1)
    for p in range(2, 2*bound):
        if not prime[p]:
            continue
        six, twelve = neighbor(p, 6), neighbor(p, 12)
        if six and not twelve:
            triplet = p >= 6 and prime[p-6] and prime[p+6]
            pool[bool(triplet)].append(p)
        if twelve and not six:
            pure12[p] = 1

    def found(n, starts):
        for p in starts:
            if p > 2*n-2:
                break
            if pure12[2*n-p]:
                return True
        return False

    counts = [0]*4
    failures = []
    e6 = []
    for n in range(301, bound+1):
        kind = int(found(n, pool[0])) + 2*int(found(n, pool[1]))
        counts[kind] += 1
        if kind == 0:
            failures.append(n)
        if not center6(n, prime):
            e6.append(n)
    return counts, failures, e6


if __name__ == '__main__':
    c, failures, e6 = pure_scan(22000)
    print('pure counts [none,doublet only,triplet only,both]', c)
    print('first misses', failures[:12], 'E6', e6)


def check_by_bitsets(bound):
    # Independent primality test and Boolean sumsets for the two orientations of P6.
    limit = 2*bound
    ps = {p for p in range(2, limit+13)
          if all(p%d for d in range(2, isqrt(p)+1))}
    partners = lambda p, d: (p-d in ps) or (p+d in ps)
    right = sum(1 << p for p in ps if p <= limit and partners(p, 12) and not partners(p, 6))
    sums = [0, 0]
    for p in ps:
        if p <= limit and partners(p, 6) and not partners(p, 12):
            kind = int(p-6 in ps and p+6 in ps)
            sums[kind] |= right << p
    totals = [0]*4
    lost = []
    for n in range(301, bound+1):
        k = ((sums[0] >> (2*n)) & 1) + 2*((sums[1] >> (2*n)) & 1)
        totals[k] += 1
        if not k:
            lost.append(n)
    return totals, lost


if __name__ == '__main__':
    assert check_by_bitsets(22000) == (c, failures)
    print('last pure miss', failures[-1])
