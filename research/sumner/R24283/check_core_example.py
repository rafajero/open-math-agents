"""Check one tree and two cut certificates, with no tournament enumeration."""
import json
import runpy
from pathlib import Path

here = Path(__file__).resolve().parent
old = runpy.run_path(str(here.parent / 'R24280' / 'structural_witness.py'))['check']()

def check(subdivide):
    arcs = set(map(tuple, old['directed_edges']))
    if subdivide:
        arcs.remove(('s0', 't1'))
        arcs.update([('s0', 'z'), ('z', 't1')])
    vertices = {v for edge in arcs for v in edge}
    neighbors = {v: {w for w in vertices if (v,w) in arcs or (w,v) in arcs} for v in vertices}
    def component(start, allowed):
        active = [start]; seen = {start}
        while active:
            v = active.pop()
            for w in neighbors[v] & allowed - seen:
                seen.add(w); active.append(w)
        return seen
    assert len(arcs) == len(vertices)-1 and component('s0', vertices) == vertices
    required = [v for v in vertices if sum(b==v for _,b in arcs)!=1 and sum(a==v for a,_ in arcs)!=1]
    leaves = [v for v in vertices if len(neighbors[v])==1]
    assert len(required)>4 and len(leaves)>4 and len(vertices)+4<=3*len(leaves) and len(vertices)-len(leaves)>=5
    pruned = vertices-{'l2_0','l2_1'}
    assert ('s2','t2') in arcs and set(['s2','t2'])<=pruned
    allowed=pruned-{'s0'}; z='z' if subdivide else 't1'
    B=component('t0',allowed); C=component(z,allowed)
    assert B|C==allowed and not B&C
    anchor='t1' if subdivide else 's1'
    H=component(z,C-{anchor})
    b,c,d=len(B),len(C),len(H)
    assert d<=b and b+d<=c+1 and b>=2
    return {'key': 'subdivision' if subdivide else 'original', 'data':{'n':len(vertices),'leaves':len(leaves),'forced_heart_vertices':len(required),'b':b,'c':c,'d':d,'z':z,'anchor':anchor,'degree_z_in_C':len(neighbors[z]&C)},'result':'Tree hypotheses and cut-size inequalities verified; no host checked.'}

if __name__ == '__main__':
    rows=[check(False),check(True)]
    (here/'core_examples.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
