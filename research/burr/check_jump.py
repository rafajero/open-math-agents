"""Small reproducible checks. The universal claims are in JumpBound.lean."""
import json, itertools, collections
from check_wide import example


def windows():
    for a in range(2, 6):
        for d in (1, 2):
            n = 2*a+2*d
            for m in range(1, 1 << n, 2):
                good = [j for j in range(n) if m >> j & 1]
                b = max(j for i, j in enumerate(good) if j <= a+2*d and j <= 2*i)
                inside = sum(b <= j < b+a for j in good)
                before = good.index(b)
                assert before >= d or 2*inside <= a
                yield "window", (a, d, m), (b, before, inside)


def profiles():
    # All supports and loads 0..2 on x_2,...,x_i with x_i occupied.
    for i in range(3, 10):
        c = i+1 if i == 3 else i+3
        for mult in itertools.product(range(3), repeat=i-1):
            if mult[-1] == 0:
                continue
            pos = [j for j, t in enumerate(mult, 2) for _ in range(t)]
            loss = [0 if j == i else 1 if j == 3 else 3 for j in pos]
            cap = [len(pos)-v//2 for v in loss]
            # The smallest possible union for nested lists is their maximum size.
            assert all(j <= v for j, v in enumerate(sorted(cap), 1))
            assert all(2*sum(v >= u for v in loss)+u <= 2*len(pos)+1 for u in loss)
            yield "three", (c, i, mult), (len(pos), len(set(pos)), min(cap))


def repair():
    old = example()
    e = set(map(tuple, old["arcs"]))
    path = [10, 9, 7, 6, 5, 4, 3]
    tip, leaf = 2, 8
    assert len(set(path+[tip, leaf])) == 9
    assert all(a in e for a in zip(path, path[1:]))
    assert (path[-4], tip) in e and (leaf, path[-5]) in e
    yield "T16", old["tight"][0], (path, tip, leaf)


def limit():
    # Abstract predecessor pattern, not a digraph counterexample.
    r, i, a, d = 6, 7, 4, 6
    n = 2*a+2*d+i-r
    good = list(range(0, n, 3))
    assert len(good) == a+d-r//2
    outside = {b: sum(j < b or j >= b+a for j in good) for b in good if b+a <= n}
    assert max(outside.values()) == d-1
    yield "limit", (r, i, a, d, n, good), outside


def tests():
    yield from windows()
    yield from profiles()
    yield from repair()
    yield from limit()


if __name__ == "__main__":
    print(json.dumps(dict(counts=collections.Counter(t for t, _, _ in tests()),
                          repair=list(repair()), limit=list(limit())), ensure_ascii=False))
