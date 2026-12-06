"""Test R33's frozen catalogue in the next block, with independent checks of first failures."""
import csv
import sys
from math import isqrt
from pathlib import Path
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(OUT.parent / "round33"))
from window import arrays

def trial(z):
    return z >= 2 and all(z % r for r in range(2, isqrt(z) + 1))

def endpoints(n, a, qualified):
    q = 2 * n - a
    return qualified(q) or qualified(q - 6), qualified(q) or qualified(q + 6)

def direct(z):
    return trial(z) and any(trial(z + d) for d in (-12, -6, 6, 12))

def certify(n, anchors, shared):
    left = right = False
    for rank, a in enumerate(anchors, 1):
        if a + 18 > 2 * n:
            break
        l, r = endpoints(n, a, direct)
        left |= l
        right |= r
        if (l and r) if shared else (left and right):
            return rank, a
    raise ValueError(n)

if __name__ == '__main__':
    start, stop = 29001, 100000
    _, Q, anchors = arrays(2 * stop + 36)
    fixed = anchors[:64]
    assert fixed == [a for a in range(2, fixed[-1] + 1) if trial(a) and trial(a + 6)]
    rows = []
    for band in range(start, stop + 1, 1000):
        end = min(band + 999, stop)
        counts = [0, 0]
        first = [None, None]
        for n in range(band, end + 1):
            left = right = shared = False
            for a in fixed:
                l, r = endpoints(n, a, Q.__getitem__)
                left |= l
                right |= r
                shared |= l and r
                if shared:
                    break
            for j, success in enumerate([shared, left and right]):
                counts[j] += success
                if not success and first[j] is None:
                    first[j] = n
        row = [band, end, *counts]
        for j, n in enumerate(first):
            certificate = certify(n, anchors, j == 0) if n else (None, None)
            assert not n or certificate[0] > 64
            row.extend([n, *certificate])
        rows.append(row)
    with (OUT / 'results.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['n_first','n_last','shared64','separate64','first_shared_miss','first_shared_rank','first_shared_anchor','first_separate_miss','first_separate_rank','first_separate_anchor'])
        w.writerows(rows)
    print('anchors through',fixed[-1], 'cases',stop-start+1, 'covered', *(sum(row[i] for row in rows) for i in (2,3)))
    for i in (4,7):
        print('first miss',next(row[i:i+3] for row in rows if row[i]))
