from pathlib import Path
import sys,subprocess
from collections import Counter
def jobs(exe,rows):
    text=''.join(' '.join(map(str,(cap,skip,len(g),*g)))+'\n' for g,cap,skip in rows)
    run=subprocess.run([str(exe)],input=text,text=True,check=True,capture_output=True)
    results=[tuple(map(int,l.split())) for l in run.stdout.splitlines()]
    assert len(results)==len(rows)
    return results
def data(path):
    for l in path.read_text().splitlines()[1:]:
        gs,six,_=l.split()
        if six=='-': yield tuple(map(int,gs.split(',')))
def run(tabs,exe,dest):
    dest.mkdir(exist_ok=True)
    for t in (8,7):
        entries=list(data(tabs/f't{t}.tsv'))
        pending=list(entries); summary=Counter(); result={}
        steps=(['old'] if t==8 else [])+['one','two','three']
        for name in steps:
            rows=[]
            for g in pending:
                skip=next(i for i,s in enumerate(g) if s.bit_count()==6) if name=='old' else -1
                cap={'old':3,'one':1,'two':2,'three':3}[name]
                rows.append((g,cap,skip))
            answers=jobs(exe,rows)
            unresolved=[]
            for (g,_,_), (ok,n,w) in zip(rows,answers):
                if ok:result[g]=(name,n);summary[name]+=1
                else:unresolved.append(g)
            print(t,name,'tested',len(pending),'left',len(unresolved),'nodes',sum(n for _,n,_ in answers),flush=True)
            pending=unresolved
        with (dest/f'result{t}.tsv').open('w') as f:
            for g in entries:
                flag,n=result.get(g,('unresolved',0))
                print(','.join(map(str,g)),flag,n,sep='\t',file=f)
        print('summary',t,dict(summary),'unresolved',len(pending),flush=True)
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
