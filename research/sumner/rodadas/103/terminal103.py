"""Find a terminal block and its embedding in Paley7 in any oriented tree.
Vertices are 0..n-1. An input arc (a,b) means a -> b. None denotes failure.
"""
from forests103 import paley

def terminal_embedding(n, arcs):
    adj=[[] for _ in range(n)]
    if n<1 or len(arcs)!=n-1:
        raise ValueError('expected a nonempty tree')
    for x,y in arcs:
        if min(x,y)<0 or max(x,y)>=n or x==y:
            raise ValueError('invalid arc')
        adj[x].append((y,True))
        adj[y].append((x,False))
    parent={0:None}
    order=[0]
    for u in order:
        for v,_ in adj[u]:
            if v!=parent[u]:
                if v in parent: raise ValueError('cycle')
                parent[v]=u
                order.append(v)
    if len(order)!=n: raise ValueError('disconnected')
    states={}
    for u in reversed(order):
        # Each witness contains at most seven pairs (input vertex, assigned color).
        acc={(-1,0):()}
        for col in range(7): acc[col,1<<col]=((u,col),)
        for v,forward in adj[u]:
            if parent.get(v)!=u: continue
            nxt={}
            children=states.pop(v)
            for (cu,mu),wu in acc.items():
                for (cv,mv),wv in children.items():
                    if mu & mv: continue
                    a,b=(cu,cv) if forward else (cv,cu)
                    if a>=0 and (b<0 or not paley(a,b)): continue
                    nxt.setdefault((cu,mu|mv),wu+wv)
            acc=nxt
        states[u]=acc
    return next((w for (_,mask),w in states[0].items() if mask==127),None)
