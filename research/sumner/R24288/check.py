import json
for r in range(5,26):
    for H in range(3,101):
        n=(r+6)*H-r
        # Worst endpoint distance, worst peripheral count, and last star arm.
        b=r+4
        h=H//2-1
        M=6+(r+6)*h
        a=2*n-3*b-29
        c=2*(n+M-2)+M-1+4-6*(M+3)-4*h
        star=n-2-(r+6)*(H-2)
        assert a>=0 and star==r+10 and (not h or (c>=0 and M-1>=10+2*h))
        print(json.dumps(dict(key=f'{r}-{H}',r=r,H=H,n=n,remote=a,near=c if h else None,star=star,result='ok')))
