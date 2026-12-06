"""Generate kernel certificates starting from the four actual sinks and growing to order eight."""
from itertools import combinations
from pathlib import Path
from search105 import canon,features,ordered,extensions
from audit105 import marks,star
from forests103 import embeddings
from certify104 import code
import sys

def witness(n,es):
    for vs in combinations(range(n),7):
        lab={v:i for i,v in enumerate(vs)}
        if any(a in lab and b not in lab for a,b in es):continue
        p=embeddings([(lab[a],lab[b]) for a,b in es if a in lab])
        if p is not None:
            return [vs[p.index(i)] for i in range(7)]
    return None

def edge_text(es):
    return '['+','.join('(%d,%d)'%edge for edge in es)+']'

def generate(dest):
    dest.mkdir(exist_ok=True)
    level=[()]; counts=[]
    for n in range(4,8):
        cases=[];nxt=[];idx={};owners={};positive=0
        for es in level:
            row=[]
            for _,g in sorted(extensions(n,es)):
                k,order=ordered(n+1,g)
                if k not in owners:
                    w=witness(n+1,g)
                    owners[k]=(order,w)
                    if w is None:idx[k]=len(nxt);nxt.append(g)
                other,w=owners[k]
                relabel=dict(zip(order,other))
                if w is not None:
                    inv={b:a for a,b in relabel.items()}
                    row.append(code([inv[v] for v in w],n+1));positive+=1
                else:
                    assert idx[k]<128
                    row.append(-1-idx[k]-128*code([relabel[i] for i in range(n+1)],n+1))
            cases.append(row)
        rows=[]
        for g in nxt:
            rr=[0]*(n+1)
            for a,b in g:rr[a]|=1<<b
            rows.append(rr)
        header=['import Sumner_Census105','open SumnerLocal.Round104.Census SumnerLocal.Round105.Census',
                'set_option maxHeartbeats 100000000','set_option maxRecDepth 60000',
                'set_option linter.hashCommand false',f'namespace Four{n}']
        src=header+['def nextLevel : List Graph := '+str(rows)]
        for i,(es,cs) in enumerate(zip(level,cases)):
            src.append(f'theorem case_{i} : check {n} {edge_text(es)} nextLevel {cs} = true := by decide')
        src += [f'#print axioms case_{i}' for i in range(len(level))]+[f'end Four{n}']
        (dest/f'Four{n}.lean').write_text('\n'.join(src)+'\n')
        counts.append((n,len(level),sum(map(len,cases)),positive,len(nxt)));level=nxt
    src=header[:-1]+['namespace Four8'];numstar=0;repaired=0
    for i,es in enumerate(level):
        assert len(set(features(8,es)[2]))==1
        certs=[]
        if star(8,es):numstar+=1
        else:
            for pair,g in marks(8,es):
                m=len(g)+1;w=witness(m,g)
                assert w is not None
                certs.append(code(w,m));repaired+=1
        src.append(f'theorem case_{i} : verdict {edge_text(es)} {certs} = true := by decide')
    src += [f'#print axioms case_{i}' for i in range(len(level))]+['end Four8']
    (dest/'Four8.lean').write_text('\n'.join(src)+'\n')
    print('order, representatives, legal extensions, direct witnesses, next representatives:',counts)
    print('Eight:',len(level),'connected failures,',numstar,'stars,',repaired,'marked restorations.')
def verify_links(dest):
    """Check the actual emitted Lean syntax at the interfaces between levels."""
    import ast
    import re
    expected = [[0,0,0,0]]
    for n in range(4,9):
        source = (dest/f'Four{n}.lean').read_text().splitlines()
        edges = [ast.literal_eval(re.search(r'(?:check [4-7]|verdict) (\[.*?\]) ', line)[1])
                 for line in source if line.startswith('theorem case_')]
        actual = [[sum(1<<v for u,v in es if u==i) for i in range(n)] for es in edges]
        assert actual == expected, f'disconnected table at order {n}'
        if n < 8:
            table = next(line for line in source if line.startswith('def nextLevel'))
            expected = ast.literal_eval(table.split(':=',1)[1].strip())
    print('All five emitted tables linked in order, starting with four isolated sinks.')

if __name__=='__main__':
    dest=Path(sys.argv[1])
    generate(dest)
    verify_links(dest)
