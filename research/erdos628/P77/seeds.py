from enum77 import *
for r,q in start():
 print(len(r),*r,end=' ')
 for i in range(3):
  a=masks([set(x for x in row if x//16==i) for row in q])
  print(len(a),*a,end=' ')
 print()
