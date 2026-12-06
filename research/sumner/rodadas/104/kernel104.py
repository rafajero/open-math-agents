"""Emit one reproducible Lean file per order from certify104.py certificates."""
import sys
from pathlib import Path
from collections import defaultdict

def main(work):
    levels=defaultdict(list)
    for line in (work/'certs.txt').read_text().splitlines():
        n,i,es,cert=line.split()
        n=int(n); es=[] if es=='-' else [divmod(int(e),n) for e in es.split(',')]
        levels[n].append((es,cert))
    for n,entries in levels.items():
        if n>13: break
        nextrows=[]
        for edges,_ in (levels.get(n+1,[]) if n<13 else []):
            rows=[0]*(n+1)
            for a,b in edges:rows[a]+=1<<b
            nextrows.append(rows)
        ls=['import Sumner_Check104','open SumnerLocal.Round104.Census','namespace CensusLevel'+str(n),
            'set_option maxHeartbeats 120000000','set_option maxRecDepth 100000','set_option linter.hashCommand false',
            'def following : List Graph := '+str(nextrows)]
        for i,(es,certs) in enumerate(entries):
            edges='['+','.join('(%d,%d)'%e for e in es)+']'
            if n<13:
                claim=f'check {n} {edges} following [{certs}] = true'
            else:claim=f'innerCount {n} {edges} ≤ 4'
            ls.append(f'theorem entry{i} : {claim} := by decide')
        ls+=['#print axioms entry'+str(i) for i in range(len(entries))]
        ls.append('end CensusLevel'+str(n))
        (work/f'Level{n:02}.lean').write_text('\n'.join(ls)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
