#!/usr/bin/env python3
"""Exact finite checks; these are not a counterexample to Sumner."""
import itertools
import json
from pathlib import Path


def check():
    sources = [f's{i}' for i in range(5)]
    hubs = [f't{j}' for j in range(6)]
    leaves = [f'l{j}_{k}' for j in range(6) for k in range(3)]
    vertices = sources + hubs + leaves
    arcs = {(sources[i], hubs[j]) for i in range(5) for j in (i, i+1)}
    arcs |= {(hubs[j], f'l{j}_{k}') for j in range(6) for k in range(3)}
    def degrees(v, keep):
        return (sum(a in keep and b == v for a,b in arcs),
                sum(a == v and b in keep for a,b in arcs))
    all_v = set(vertices)
    indeg = {v: degrees(v, all_v)[0] for v in vertices}
    outdeg = {v: degrees(v, all_v)[1] for v in vertices}
    reached = {vertices[0]}
    while True:
        enlarged = reached | {b for a,b in arcs if a in reached} | {a for a,b in arcs if b in reached}
        if enlarged == reached:
            break
        reached = enlarged
    assert reached == all_v and len(arcs) == len(vertices)-1
    assert all((b,a) not in arcs and a != b for a,b in arcs)
    actual_leaves = {v for v in vertices if indeg[v]+outdeg[v] == 1}
    assert actual_leaves == set(leaves)
    forced_heart = [v for v in vertices if indeg[v] != 1 and outdeg[v] != 1]
    assert forced_heart == sources + hubs[1:-1]
    assert len(forced_heart) == 9 > 4
    assert len(vertices) == 29 and len(leaves) == 18
    assert 4 < len(leaves) and len(vertices)+4 <= 3*len(leaves)
    assert 5 <= len(vertices)-len(leaves)
    checks = []
    for j in range(6):
        for removed in itertools.combinations([f'l{j}_{k}' for k in range(3)],2):
            keep = all_v - set(removed)
            retained_sources = [v for v in vertices if v in keep and degrees(v,keep)[0] == 0]
            assert retained_sources == sources
            for s in retained_sources:
                children = [b for a,b in arcs if a == s and b in keep]
                assert len(children) == 2
                assert all(degrees(child,keep)[1] >= 1 for child in children)
            checks.append({'parent': hubs[j], 'removed': list(removed),
                           'sources': len(retained_sources), 'binary_sources_with_terminal_child': 0})
    return {'kind': 'exact_finite_verification', 'target': 'tree-only conditions of R4.H2; no host or nonembedding claim',
            'order': len(vertices), 'arcs': len(arcs), 'leaves': len(leaves),
            'core': len(vertices)-len(leaves), 'connected_acyclic': True,
            'forced_four_heart_vertices': forced_heart, 'forced_four_heart_count': len(forced_heart),
            'four_heart_impossible_reason': 'Every vertex outside the four-heart has indegree 1 or outdegree 1, whereas these nine have neither.',
            'prunings_checked': len(checks), 'pruned_source_checks': sum(x['sources'] for x in checks),
            'terminal_child_found': False, 'checks': checks,
            'vertices': vertices, 'directed_edges': sorted(map(list,arcs))}

if __name__ == '__main__':
    result = check()
    target = Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    rows = [{'key': f"pruning-{i:02d}", 'data': row, 'result': 'All five retained sources are binary and none has a terminal child.'} for i,row in enumerate(result['checks'],1)]
    target.with_name('structural_rows.json').write_text(json.dumps(rows, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('order','arcs','leaves','core','forced_four_heart_count','prunings_checked','pruned_source_checks','terminal_child_found')}, ensure_ascii=False))
