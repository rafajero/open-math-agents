"""Check the fee, the obstruction to a uniform zero fee, and numerical consequences."""
import csv,sys,itertools
w=csv.writer(sys.stdout)
w.writerow(['family','key','values'])
for b in range(1,33):
    t=max(0,2*b-3)
    s=max(0,t*(t+1)//2-2*b)
    # A transitive chain of t candidates below the seed, each with private suppliers.
    # Give each candidate one more external supplier than its deficit.
    deficits=[t-j for j in range(t)]
    assert sum(deficits)==t*(t+1)//2
    assert (s==0)==(b<=3)
    w.writerow(['fee',b,t,sum(deficits),s,int(s==0)])
    for l in range(128):
        k=max(5,3*s-4)+l
        i=(k+13)//3-s
        assert i>=3
        def minimum(j):return 2**(j-1)*(k+16-3*(j+s))+k+2*s-12
        n=minimum(i)
        assert n==max(minimum(j) for j in range(3,i+1))
        assert 2*n+24==2**i*(k+16-3*(i+s))+2*k+4*s
        if b<=3:assert n>=89
        w.writerow(['gap',128*(b-1)+l,b,k,s,i,n,1])
for m in range(1,6):
    for bits in range(1<<(m*(m-1)//2)):
        deg=[0]*m
        for j,(u,v) in enumerate(itertools.combinations(range(m),2)):
            deg[u if bits>>j&1 else v]+=1
        for t in range(6):
            cost=sum(max(0,t-d) for d in deg)
            assert 2*cost<=t*(t+1)
        w.writerow(['tournament',str(m)+'-'+str(bits),m,bits,max(deg),1])
