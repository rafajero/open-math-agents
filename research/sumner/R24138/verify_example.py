"""Replay the eight-leaf balanced counterexample for a fixed core embedding."""
from itertools import combinations

rows = [950529652, 16377, 16370, 16341, 1073725632, 1073725464, 1073725600, 1073725473, 785003761, 368701936, 1028313840, 653510640, 711911665, 376704240, 711401742, 111829262, 916370702, 924852750, 52596494, 527853583, 298243343, 714147086, 824672271, 625898510, 304216335, 483395087, 695488527, 30910990, 749000974, 186425870]
vertices = set(range(30))
core = set(range(8))
free = vertices - core

def arc(x, y):
    return bool(rows[x] & (1 << y))

assert len(rows) == 30 and all(0 <= r < 2**30 for r in rows)
assert all(not arc(x, x) for x in vertices)
assert all(arc(x, y) != arc(y, x) for x, y in combinations(vertices, 2))
assert all(11 <= sum(arc(x, y) for y in vertices) <= 18 for x in vertices)
assert sum(arc(0, y) for y in vertices) >= 15

# The oriented core is the path 0,...,7 with edge directions inherited from G.
# Leaf 8+p is adjacent only to p. Its arc goes out of p iff p<4.
choices = {p: {y for y in free if (arc(p, y) if p < 4 else arc(y, p))}
           for p in core}
assert set.union(*(choices[p] for p in range(1, 8))) == set(range(8, 14))

modules_checked = 0
for candidate in combinations(range(30), 5):
    group = set(candidate)
    assert any(0 < sum(arc(z, x) for x in group) < 5 for z in vertices - group)
    modules_checked += 1
assert modules_checked == 142506
print("Tournament of order 30, minimum semidegree 11, 7 leaves with 6 candidates.")
print(f"All {modules_checked} five-vertex sets have an external distinguisher.")

# Check the additional H2 hypotheses on the tournament and the oriented tree.
degree = [sum(arc(v, w) for w in vertices) for v in range(30)]
assert sum(d not in (14, 15) for d in degree) >= 8
assert any(d < 12 or d > 17 for d in degree)

def reachable(start, domain, adjacent):
    reached = {start}
    while True:
        more = {v for v in domain - reached if any(adjacent(u, v) for u in reached)}
        if not more:
            return reached
        reached.update(more)

for removed in [set(), *({v} for v in vertices)]:
    domain = vertices - removed
    start = min(domain)
    assert reachable(start, domain, arc) == domain
    assert reachable(start, domain, lambda x, y: arc(y, x)) == domain

tree = set(range(16))
arcs = {(p, p+1) if arc(p, p+1) else (p+1, p) for p in range(7)}
arcs.update((p, 8+p) if p < 4 else (8+p, p) for p in core)
def adjacent(x, y):
    return (x, y) in arcs or (y, x) in arcs
for four in combinations(tree, 4):
    heart = set(four)
    if reachable(four[0], heart, adjacent) != heart:
        continue
    outside = tree - heart
    obstruction = False
    while outside:
        component = reachable(min(outside), outside, adjacent)
        outside -= component
        indegree_one = all(sum((y, x) in arcs for y in tree) == 1 for x in component)
        outdegree_one = all(sum((x, y) in arcs for y in tree) == 1 for x in component)
        if not (indegree_one or outdegree_one):
            obstruction = True
            break
    assert obstruction
print("Additional H2 hypotheses verified, including the four-vertex exclusion.")
