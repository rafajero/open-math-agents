"""Finite obstruction to insisting on an exactly ranked initial segment in Wide.splitAt."""
import itertools,json
def example():
    n=16
    vertices=range(n)
    f=[1,1]+list(range(2,10))+[0]*6
    special={4:{3,2,7,6},5:{4,2,7},6:{5,2},7:{6,1,0,*range(10,16)}}
    E=set()
    for x,y in itertools.combinations(vertices,2):
        if x in special and y in special:assert (y in special[x])!=(x in special[y])
        if x in special:xy=y in special[x]
        elif y in special:xy=x not in special[y]
        elif x>=10:xy=(x-y)%6<=2
        else:xy=False
        E.add((x,y) if xy else (y,x))
    assert len(E)==120 and all((i,j) in E or (j,i) in E for i,j in itertools.combinations(vertices,2))
    incoming=lambda v:{x for x in vertices if (x,v) in E}
    out=lambda v:{x for x in vertices if (v,x) in E}
    for v in vertices:
        if not f[v]:
            assert len(incoming(v))<=6
            continue
        assert any(2*sum(f[i]==0 or f[i]>t for i in incoming(v))+t>=13 for t in range(min(2,f[v])))
        if f[v]==1:
            assert sum(f[i]==1 for i in out(v))<=1
        else:
            assert any(f[i]==f[v]-1 for i in out(v))
            assert sum(0<f[i]<f[v] for i in out(v))>=2
    def gen(path,mode):
        if len(path)==7:
            for w in sorted(out(path[3])-set(path)):
                yield path+[w], sorted(incoming(path[2])-set(path)-{w})
            return
        for v in sorted(out(path[-1])-set(path)):
            if mode=='tight' and f[v]+1!=f[path[-1]]:continue
            if mode=='decreasing' and not (0<f[v]<f[path[-1]]):continue
            yield from gen(path+[v],mode)
    tight=[pair for v in range(10) for pair in gen([v],'tight')]
    dec=[pair for v in range(10) for pair in gen([v],'decreasing')]
    assert tight==[([9,8,7,6,5,4,3,2],[])]
    repaired=[pair for pair in dec if pair[1]]
    assert len(dec)==20 and repaired
    return dict(case='T16',c=7,r=3,d=1,leafAt=4,rank=f,arcs=sorted(E),
                tight=tight,decreasing=dec,repairs=len(repaired),first=repaired[0])
if __name__=='__main__':print(json.dumps(example()))
