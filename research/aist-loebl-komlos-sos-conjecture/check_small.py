"""All length profiles for the two end cases in SmallSpiders.md."""
from itertools import combinations_with_replacement
import json, sys


def cases():
    for a in (6,7):
        k = 2*a-1
        seen = 0
        for legs in combinations_with_replacement(range(1, k+1), a-3):
            if sum(legs)!=k or sum(v%2 for v in legs)!=1:
                continue
            seen += 1
            seq=sorted((i for i in legs if i>=3),reverse=True)
            if a==6 and legs==(3,4,4):
                seq=[3,4,4]
            for f in range(4):
                special=(a==6 and f==3 and legs in ((1,4,6),(3,4,4)))
                A=P=0
                log=[]
                for j,length in enumerate(seq):
                    t=length-2
                    D=k-1-P
                    R=k-f-A
                    assert R>0
                    dfs=(D-2*t+1)*((R+t-1)//t)-2*A-1
                    four=(D-2)*R-2*A-1 if t==2 and D>=3 else -1
                    cost=length-1
                    if j==0 and special:
                        method='low contact'
                        assert f>=2 and (length==3 or 7+3*(length-4)<=k+2)
                        cost-=1
                    elif length==8 and dfs<=0:
                        method='rotation'
                        assert P==0 and R>=8 and D>=10
                    else:
                        assert max(dfs,four)>0
                        method='DFS' if dfs>=four else 'four'
                    log.append([length,method,A,D,R,dfs,four])
                    P+=length-1
                    A+=cost
                assert k-f-A>=legs.count(2)
                yield dict(a=a,k=k,legs=legs,f=f,steps=log)
        assert seen=={6:6,7:7}[a]

if __name__=='__main__':
    out=list(cases())
    if '--jsonl' in sys.argv:
        for row in out:
            print(json.dumps(row))
    else:
        for row in out:
            if row['f']==3:
                print(row['a'],row['legs'],[max(v[-2:]) if v[1] in ('four','DFS') else v[1] for v in row['steps']])
        print(len(out),'profile and degree combinations')
