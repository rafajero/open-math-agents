"""L11 independent finite checks. Run using python3 verify_union.py."""
from itertools import combinations, product


def rank_checks(n, alphabet):
    """For each graph check all eligible sublists at each relevant threshold."""
    edges = list(combinations(range(n), 2))
    for idx, word in enumerate(product(alphabet, repeat=len(edges))):
        inc = [0] * n
        for (u, v), c in zip(edges, word):
            if c:
                if c < 0:
                    u, v = v, u
                inc[v] |= 1 << u
        slack = [n]
        parts = [[]]
        # Minimum closed union surplus over nonempty subsets.
        for mask in range(1, 1 << n):
            vs = [z for z in range(n) if mask >> z & 1]
            parts.append(vs)
            bag = mask
            for z in vs:
                bag |= inc[z]
            slack.append(min([bag.bit_count()-len(vs)] +
                             [slack[mask ^ (1 << z)] for z in vs]))
        count = blocked = 0
        for l in range(n-1):
            weight = [u.bit_count()-l for u in inc]
            rank = [0]
            for mask in range(1, 1 << n):
                vs = parts[mask]
                rho = len(vs) if slack[mask] > l else max(
                    rank[mask ^ (1 << v)] for v in vs)
                rank.append(rho)
                q = [weight[v] for v in vs]
                if min(q) <= 0:
                    continue
                # The smallest permissible r with p=rho+1 is hardest.
                r = max(max(q), rho+1)
                assert sum(q) <= rho*r
                count += 1
                blocked += rho < len(vs)
        print('rank', n, idx, count, blocked)


def paley():
    residues = {z*z % 11 for z in range(1, 11)}
    inc = [{u for u in range(11) if (v-u) % 11 in residues} for v in range(11)]
    for y in range(11):
        for P in combinations(sorted(set(range(11))-{y}), 6):
            worst, surplus = 0, 11
            for k in range(1, 7):
                for U in combinations(P, k):
                    worst = max(worst, min(len(inc[z].intersection(U+(y,))) for z in U))
                    bag = set(U).union(*(inc[z] for z in U))
                    surplus = min(surplus, len(bag)-k)
            assert worst > 1 and surplus >= 5
            print('paley', y, *P, worst, surplus)


def frontier():
    """One deliberately overlapping example per residual pair and direction."""
    for b in range(1, 10):
        r = 2*b+5
        for s in range(1, b+1):
            if 5*(2*b+31) <= (b+1)*(r+s):
                continue
            a, i, j = r+2, 2, 1
            t = a+b
            m = t+r+s+i+j
            k = m+2
            n = 2*k-2
            x, y = 0, 1
            P = list(range(2, 2+r))
            Q = list(range(2+r, 2+r+s))
            I = list(range(2+r+s, 2+r+s+i))
            J = [I[-1]+1]
            B = J[-1]+1
            O = list(range(B, n))
            assert len(O) >= t+s-1
            arcs = {(x, y)}
            arcs.update((x, z) for z in I)
            arcs.update((z, y) for z in J)
            arcs.update((z, w) for z in Q for w in [x, y]+I+J+O[:t+s-1])
            arcs.update((z, w) for z in [x, y]+Q+I+J+O[:t-1] for w in P)
            arcs.update((w, z) for z in O[t-1:] for w in P)
            for u, v in combinations(range(n), 2):
                if (v, u) not in arcs:
                    arcs.add((u, v))
            assert len(arcs) == n*(n-1)//2
            assert [sum((v, z) in arcs for v in range(n)) for z in P] == list(range(m-r+1, m+1))
            assert min(sum((z, v) in arcs for v in range(n)) for z in Q) >= m+1
            # All weak parents share exactly t-1 external candidates.
            # Load the last parent on either side as heavily as possible.
            tree = {(x, y)} | {(x, z) for z in P+I} | {(z, y) for z in Q+J}
            tree.update((B+h, P[min(h, r-1)]) for h in range(a))
            tree.update((Q[min(h, s-1)], B+a+h) for h in range(b))
            assert B+t == k and len(tree) == k-1
            for flip in (0, 1):
                if flip:
                    tree = {(v, u) for u, v in tree}
                    arcs = {(v, u) for u, v in arcs}
                assert {z for e in tree for z in e} == set(range(k)) and tree <= arcs
                print('frontier', b, s, r, flip, k, n)


if __name__ == '__main__':
    rank_checks(4, (-1, 0, 1))
    rank_checks(5, (-1, 1))
    paley()
    frontier()
