"""Write the independently checked obstruction IDs for each failed target class."""
from pathlib import Path
import sys, csv
from search104 import canon,features,shape,classify

def report(work):
    out={}
    for question,ans in zip((work/'queries.dat').read_text().splitlines(),(work/'answers.dat').read_text().splitlines(),strict=True):
        n,failed,k,*edges=map(int,question.split())
        if n<7 or failed==0:continue
        es=[divmod(e,n) for e in edges]
        o,inn,p=features(n,es)
        if len(set(p))!=1 or o.count(0)!=3 or sum(a==0 and b==1 for a,b in zip(o,inn))!=2:continue
        ok,nb,mask=map(int,ans.split())
        item=(shape(o,es),sum(a+b>=2 for a,b in zip(o,inn)),nb,
            ','.join(str(i+1) for i in range(13) if mask&(1<<i)))
        key=(n,canon(n,es))
        if key in out: assert out[key][0]==item
        else:out[key]=item,es
    with (work/'obstructions.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['order','forks','nonleaves','terminal seven-sets','minimal pattern IDs (union)','arcs'])
        for (n,_),(item,es) in sorted(out.items()):
            w.writerow([n,*item,' '.join(f'{a}>{b}' for a,b in es)])
    with (work/'patterns.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['ID','arcs on vertices 0..6'])
        for i,es in enumerate(classify()[3],1):w.writerow([i,' '.join(f'{a}>{b}' for a,b in es)])
if __name__=='__main__':report(Path(sys.argv[1]))
