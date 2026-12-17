exec(open('trials.py').read().split('R[\'evasion\']')[0])
def audit(G,V,a,b,c,d):
 assert good(G.subgraph(V-{a,b}),2)
 assert not good(G,3)
 assert not G.has_edge(a,c) and not G.has_edge(b,d)
 Y=V-{a,b,c,d}
 if not all(good(G.subgraph(Y|{i}),2) for i in [a,b]):return 'odd'
 U=set(Y)
 while U:
  x=U.pop();C={x};s=[x]
  while s:
   x=s.pop()
   for y in G[x]&U:
    U.remove(y);C.add(y);s.append(y)
  if any(G[y]&{a,b,c,d}=={a,d} for y in C) and any(G[y]&{a,b,c,d}=={b,c} for y in C):return 'cross'
 raise AssertionError()
assert audit(G,V,0,1,2,3)=='cross'
cases=Counter()
for i in range(1<<12):
 H=Graph([(0,1),(2,3),(0,3),(1,2),(4,5),(5,6)],range(7))
 H.add_edges_from((v%4,4+v//4) for v in range(12) if (i>>v)&1)
 if good(H.subgraph(set(H)-{0,1}),2) and not good(H,3):
  cases[audit(H,set(H),0,1,2,3)]+=1
print(cases)
json.dump(dict(example8='cross',family7=cases),open('evade.json','w'))
