"""Second pass: choose a new core image for each possible class of host."""
from census import Counter,candidates
from functools import lru_cache
import json
@lru_cache(None)
def paths(m,arcs):
    adj=[[] for _ in range(m)]
    for x,y in arcs:adj[x].append(y);adj[y].append(x)
    result=[]
    def visit(x,path):
        if len(adj[x])==1 and len(path)>1:
            if x>path[0]:result.append(tuple(path))
            return
        for y in adj[x]:
            if y not in path:visit(y,path+[y])
    for i in range(m):
        if len(adj[i])==1:visit(i,[i])
    return result

def checks(key,arcs,mark,b,base):
    # base=5 for high, 4 for degree n-2, 3 for n-3.
    costs=Counter(2*x for x,_ in arcs)+Counter(2*y+1 for _,y in arcs)
    mark=set(mark);loss=[]
    for mask,gs,k in candidates(key):
        if any(costs[x]+(base if x%2==b and x//2 in mark else 1)>=k for x in gs):continue
        count=sum(x%2==b and x//2 in mark for x in gs)
        if count and count>2*(k-1-base)+1:continue
        loss.append(mask)
    return loss

def repair(row):
    n,arcs,key,pin,link,r=row
    if not r:return []
    key=tuple(key);arcs=tuple(map(tuple,arcs));m=n-5
    opts={}
    for b in [0,1]:
        for base in [3,4,5]:
            opts[b,base]=[(v,checks(key,arcs,v,b,base)) for v in (paths(m,arcs) if base!=3 else [tuple(range(m))])]
        opts[b,6]=[(tuple(range(m)),checks(key,arcs,range(m),b,5))]
    outcome=[]
    for small in [-1,0,1]:
        choices=[(b,5) for b in [0,1] if b!=small]
        if small!=-1:choices += [(1-small,6),(small,4),(small,3)]
        best=min((len(masks),b,base,v,masks) for b,base in choices for v,masks in opts[b,base])
        outcome.append(best[1:])
    return outcome

if __name__=='__main__':
    with open('configurations.jsonl') as f, open('paths.jsonl','w') as out:
        tally=Counter()
        for line in f:
            row=json.loads(line);r=repair(row)
            if not r:continue
            ok=all(not a[-1] for a in r)
            tally[row[0],ok]+=1
            out.write(json.dumps([row[0],row[1],row[2],r],separators=(',',':'))+'\n')
        print(tally)
