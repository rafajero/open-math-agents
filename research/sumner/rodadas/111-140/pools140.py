"""Finite induction-pool profiles for up to two sinks; standard Python 3."""
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def costs(t):
    return tuple(((a, b, c, d) for d in range(9) for c in range(13) for b in range(26) if (a := (t - b - c - d)) >= 0 and a + 2 * b + 3 * c + 4 * d == 25))

def partitions(m, q, low=1):
    if q == 1:
        if m >= low:
            yield (m,)
        return
    for x in range(low, m // q + 1):
        for tail in partitions(m - x, q - 1, x):
            yield ((x,) + tail)

@lru_cache(None)
def capacity_options(config):
    """For a shift budget of six, enumerate the capacities at each of the four allowed costs."""
    opts = {(0, (0, 0, 0, 0))}
    for cap, ports in config:
        old = opts.copy()
        for used, levels in old:
            for c in range(1, min(4, (6 - used) // ports) + 1):
                new = list(levels)
                new[c - 1] += cap
                opts.add((used + c * ports, tuple(new)))
    return set((arr for _, arr in opts))

def classify_profile(components, t, counts):
    """Try zero-cost slots, a common palette with at most two ports, then cost ceilings."""
    cap = tuple(((max(1, 2 * n - 2), l) for n, l in components))
    m = sum((n for n, _ in components))
    spare = 2 * m + 5 - sum((v for v, _ in cap))
    d = max(0, t - spare)
    if not d:
        return 'zero'
    eligible = [v for v, l in cap if l == 1]
    anchor = max([0] + [v for v, l in cap if l <= 2] + [sum(sorted(eligible)[-2:])])
    if d <= anchor:
        return 'anchor'
    left = d
    need = []
    for j in counts:
        use = min(j, left)
        need.append(use)
        left -= use
    assert left == 0
    for arr in capacity_options(cap):
        if all((sum(need[k:]) <= sum(arr[k:]) for k in range(4))):
            return 'shift'
    return 'open'

def passes_average_bound(components, t, c):
    """Compare expected incompatibilities, scaled by 21, with the two endpoints of the Hall bound."""
    m = sum((x for x, l in components))
    N = 2 * m + 5
    w = [max(1, 2 * x - 2) for x, _ in components]
    W = sum(w)
    if t < N - W + 1:
        return True
    loss = sum((h * sum((j * (3 * k if l == 1 else 21 - (7 - k) * (6 - k) // 2) for k, j in enumerate(c, 1))) for h, (_, l) in zip(w, components)))
    lo = N - t + 1
    return loss < 21 * min(lo * (N - lo + 1), W * (N - W + 1))

def enumerate_orders():
    out = []
    stats = Counter()
    by = Counter()
    for n in range(10, 21):
        m = n - 7
        N = 2 * m + 5
        by_method = Counter()
        for q in range(1, m + 1):
            for size in partitions(m, q):
                for b in [-1] + list(set(size)):
                    bridge = next((i for i, x in enumerate(size) if x == b), -1)
                    components = tuple(sorted(((x, 1 + int(i == bridge)) for i, x in enumerate(size))))
                    for t in range(7, min(N, 25) + 1):
                        for c in costs(t):
                            method = classify_profile(components, t, c)
                            if method == 'open' and passes_average_bound(components, t, c):
                                method = 'average'
                            by_method[method] += 1
                            stats[method] += 1
                            if method == 'open':
                                out.append((n, t, c, components))
                                by[n, t] += 1
        print(n, dict(by_method), flush=True)
    print('totals', stats, 'negative by n,t', sorted(by.items()))
    return out

def audit_remaining(rows):
    """Certify all remaining numerical profiles by counts of heavy boundary colours."""
    from itertools import combinations
    counts = Counter()
    for n, t, c, components in rows:
        N = 2 * n - 9
        W = sum((max(1, 2 * m - 2) for m, l in components))
        L = N - W
        bridge = any((l == 2 for _, l in components))
        singles = [max(1, 2 * m - 2) for m, l in components if l == 1]
        other = 7 - 2 * bridge
        marked = min(7, sum((l for m, l in components)))
        if marked <= 5 and L >= 8:
            worst = 0
            for total in range(max(0, 25 - L)):
                for record in partitions(total + 6, 6):
                    light = tuple((x - 1 for x in record))
                    if max(light) <= L:
                        worst = max(worst, sum((a + b > L for a, b in combinations(light, 2))))
            assert worst < 3 * (7 - marked) and 25 - 2 * (L + 1) <= L
            counts['few marked sites'] += 1
        else:
            assert N >= 13 and L >= 11
            assert sum((w >= 2 for w in singles)) + singles.count(1) // 2 < other
            if L == 11:
                assert 2 * sum(singles) // other <= N - 13
                assert max((sum((a + b > 11 for a, b in combinations(rec, 2))) for total in range(14) for row in partitions(total + 6, 6) if max((rec := tuple((x - 1 for x in row)))) <= 11)) <= 2
            counts['slack ' + str(min(12, L))] += 1
    print('terminal checks:', dict(counts))
    assert len(rows) == 155 and sum(counts.values()) == 155
if __name__ == '__main__':
    audit_remaining(enumerate_orders())
