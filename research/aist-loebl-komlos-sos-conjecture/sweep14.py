"""LKS-14. Check the moving cut for all labelled graphs on 2 to 6 vertices.

High and low labels here are arbitrary. The initial high set is a prefix.
Relabelling gives any other initial high set for a suitable graph.
"""
from itertools import combinations
from math import comb

trial = valid = 0
for n in range(2, 7):
    edges = list(combinations(range(n), 2))
    for matrix in range(1 << len(edges)):
        graph = [0] * n
        for i, (u, v) in enumerate(edges):
            if matrix >> i & 1:
                graph[u] |= 1 << v
                graph[v] |= 1 << u

        def cross(X, Y):
            return sum((graph[j] & Y).bit_count() for j in range(n) if X >> j & 1)

        def e(X):
            return cross(X, X) // 2

        for h in range(1, n + 1):
            H = (1 << h) - 1
            L = ((1 << n) - 1) ^ H
            start = e(H) + cross(H, L)
            for p in range(1, h + 1):
                for r in range(1, p + 1):
                    for w in range(3):
                        trial += 1
                        S = r + w
                        if start <= S*h + p*(n-h) - S*r + comb(r, 2):
                            continue
                        valid += 1
                        X, Y = H, L
                        while True:
                            assert X.bit_count() > r
                            assert not X & Y
                            assert (e(X) + cross(X, Y) - S*X.bit_count()
                                    - r*(Y & H).bit_count() - p*(Y & L).bit_count()
                                    > comb(r, 2) - S*r)
                            for j in range(n):
                                jmask = 1 << j
                                if Y & jmask and (graph[j] & X).bit_count() <= (p if L & jmask else r):
                                    Y ^= jmask
                                    break
                                if X & jmask and (graph[j] & Y).bit_count() <= w:
                                    X ^= jmask
                                    Y |= jmask
                                    break
                            else:
                                break
                        assert all((graph[j] & Y).bit_count() > w for j in range(n) if X >> j & 1)
                        assert all((graph[j] & X).bit_count() > (p if L >> j & 1 else r)
                                   for j in range(n) if Y >> j & 1)

print(trial, valid)
assert (trial, valid) == (5616648, 402985)
