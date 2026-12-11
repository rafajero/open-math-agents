#!/usr/bin/env python3
"""Verify an order-29 tournament and its ordinary candidates."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def reachable(start, remaining, neighbors):
    seen = {start}
    pending = [start]
    while pending:
        vertex = pending.pop()
        new = (neighbors[vertex] & remaining) - seen
        seen.update(new)
        pending.extend(new)
    return seen


def absorption_test(targets, minimum, ordered_vertices, successors):
    target_set = set(targets)
    outside_scores = [(x, len(successors[x] & target_set)) for x in ordered_vertices
                      if x not in target_set]
    lowest_score = min(score for _, score in outside_scores)
    obstruction = next((x for x, score in outside_scores if score < minimum), None)
    return {
        "key": f"j{minimum}:" + ",".join(targets),
        "data": {"j": minimum, "targets": targets},
        "result": {"absorbs": obstruction is None, "minimum_outside_hits": lowest_score,
                   "first_obstruction": obstruction},
    }


def main():
    n = 29
    pivot = "v"
    colors = tuple(f"q{i}" for i in range(4))
    ordinary = tuple(f"x{i}" for i in range(2 * n - 7))
    ordinary_set = set(ordinary)
    color_set = set(colors)
    vertices = {pivot, *colors, *ordinary}
    color_arcs = {(i, (i + 1) % 4) for i in range(4)} | {(0, 2), (1, 3)}
    arcs = {(pivot, q) for q in colors}
    arcs.update((colors[i], colors[j]) for i, j in color_arcs)
    for i, x in enumerate(ordinary):
        arcs.add((x, pivot))
        for step in range(1, (len(ordinary) + 1) // 2):
            arcs.add((x, ordinary[(i + step) % len(ordinary)]))
        for j, q in enumerate(colors):
            beats_color = j == i // 2 if i < 8 else j != (i - 8) % 4
            arcs.add((x, q) if beats_color else (q, x))

    assert len(vertices) == 2 * n - 2
    assert all((x, x) not in arcs for x in vertices)
    assert all(((x, y) in arcs) != ((y, x) in arcs) for x, y in combinations(vertices, 2))
    successors = {x: {y for y in vertices if (x, y) in arcs} for x in vertices}
    predecessors = {x: {y for y in vertices if (y, x) in arcs} for x in vertices}
    minimum_outdegree = min(map(len, successors.values()))
    minimum_indegree = min(map(len, predecessors.values()))
    assert minimum_outdegree == 4 and minimum_indegree > 4
    assert {x for x in vertices if len(successors[x]) == 4} == {pivot}
    assert len(successors[pivot]) not in (n - 1, n - 2)
    assert successors[pivot] == color_set and predecessors[pivot] == ordinary_set
    triangle = (2, 3, 0)
    for i, j in zip(triangle, triangle[1:] + triangle[:1]):
        assert (colors[i], colors[j]) in arcs
    assert all(len(successors[colors[i]] & color_set) == 1 for i in triangle[:2])

    connectivity_rows = []
    for removed in [set(), *({x} for x in sorted(vertices))]:
        remaining = vertices - removed
        start = min(remaining)
        forward = len(reachable(start, remaining, successors))
        backward = len(reachable(start, remaining, predecessors))
        assert forward == backward == len(remaining)
        connectivity_rows.append({
            "key": "deletion:none" if not removed else f"deletion:{next(iter(removed))}",
            "data": {"deleted": sorted(removed), "order": len(remaining), "start": start},
            "result": {"reachable": forward, "can_reach": backward, "strongly_connected": True},
        })

    # R24277/OfficialBalance.lean, QuartetBalanceRestriction.
    widths = Counter(len(successors[x] & color_set) for x in ordinary)
    width_total = sum(width * count for width, count in widths.items())
    width_minimum = 2 * len(ordinary) + 20
    width_balance_left = 2 * widths[0] + widths[1] + 20
    width_balance_right = widths[3] + 2 * widths[4]
    assert widths[1] >= 8
    assert width_total >= width_minimum
    assert width_balance_left <= width_balance_right

    color_internal_scores = {q: len(successors[q] & color_set) for q in colors}
    columns = {q: predecessors[q] & ordinary_set for q in colors}
    column_bounds = {}
    for q in colors:
        actual = len(columns[q])
        required = n + color_internal_scores[q]
        assert actual >= required
        column_bounds[q] = {"actual": actual, "minimum": required}
    intersection_bounds = {}
    for q, r in combinations(colors, 2):
        actual = len(columns[q] & columns[r])
        required = 11 + color_internal_scores[q] + color_internal_scores[r]
        assert actual >= required
        intersection_bounds[f"{q},{r}"] = {"actual": actual, "minimum": required}

    branch_size = 5
    star_size = n - 3 - branch_size
    required_score = n + branch_size - 3
    max_ordinary_score = max(len(successors[x]) for x in ordinary)
    high_ordinary = {x for x in ordinary if len(successors[x]) >= required_score}
    assert not high_ordinary and max_ordinary_score < required_score
    assert max_ordinary_score < n + 4 - 3

    # A separate root-flexibility test, using the same host and exact room.
    fixed_path = ordinary[:branch_size]
    assert all((x, y) in arcs for x, y in zip(fixed_path, fixed_path[1:]))
    available = ordinary_set - set(fixed_path)
    assert len(available) == 2 * star_size + branch_size - 1
    root_rows = []
    for x in ordinary[branch_size:]:
        available_score = len(successors[x] & available)
        global_score = len(successors[x])
        assert available_score >= star_size - 1
        assert global_score < required_score
        root_rows.append({
            "key": f"root:{x}",
            "data": {"candidate": x, "star_order": star_size, "fixed_path": fixed_path},
            "result": {"available_outdegree": available_score, "possible_root": True,
                       "global_outdegree": global_score, "meets_score_threshold": False},
        })

    ordered_vertices = (pivot, *colors, *ordinary)
    pair_rows = [absorption_test(pair, 1, ordered_vertices, successors)
                 for pair in combinations(ordered_vertices, 2)]
    assert len(pair_rows) == 1540
    assert all(not row["result"]["absorbs"] for row in pair_rows)
    certificate = absorption_test((pivot, "q2", "q3", "x3"), 2, ordered_vertices, successors)
    assert certificate["result"]["absorbs"]

    report = {
        "n": n,
        "host_order": len(vertices),
        "host_arcs": len(arcs),
        "ordinary_count": len(ordinary),
        "minimum_outdegree": minimum_outdegree,
        "minimum_indegree": minimum_indegree,
        "direct_degree_four_pivots": [pivot],
        "reversed_degree_four_pivots": [],
        "quartet_triangle": [colors[i] for i in triangle],
        "strong_connectivity_deletion_cases": len(connectivity_rows),
        "width_histogram": {width: widths[width] for width in range(5)},
        "width_total": {"actual": width_total, "minimum": width_minimum},
        "width_balance": {"left": width_balance_left, "right": width_balance_right},
        "columns": column_bounds,
        "pair_intersections": intersection_bounds,
        "score_threshold": {"branch_size": branch_size, "required_score": required_score,
                            "maximum_ordinary_outdegree": max_ordinary_score,
                            "high_ordinary_count": len(high_ordinary)},
        "root_flexibility": {"outstar_order": star_size, "fixed_path": fixed_path,
                             "available_count": len(available), "possible_roots": len(root_rows),
                             "minimum_available_outdegree": min(
                                 row["result"]["available_outdegree"] for row in root_rows)},
        "sink_absorption": {"j1_pairs_checked": len(pair_rows), "j1_certificate": None,
                            "j2_certificate": certificate},
        "scope": "Finite check of listed host restrictions and a separate root-count implication. "
                 "The j=2 absorption certificate excludes this host when the pattern has at least two sink leaves.",
    }
    rows = [{"key": "host:29", "data": {"n": n, "branch_size": branch_size}, "result": report},
            *connectivity_rows, *root_rows]
    directory = Path(__file__).resolve().parent
    (directory / "score_bridge_rows.json").write_text(json.dumps(rows, indent=2) + "\n")
    (directory / "absorption_rows.json").write_text(json.dumps([*pair_rows, certificate], indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
