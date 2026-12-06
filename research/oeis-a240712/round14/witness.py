from math import gcd
from pathlib import Path
import sys,csv
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round12'))
from check import edges,masks
from shapes import prime
P=510510
def search():
    with (Path(__file__).resolve().parents[1]/'round11/spectra.csv').open() as f:
        for row in csv.DictReader(f):
            if int(row['wheel'])!=P:continue
            n=int(row['target']);middle=int(row['first_start'])
            for s in range(middle-216,middle+1,12):
                es=edges(P,n,s,840)
                full=(1<<len(es))-1
                A=masks(es,19);B=masks(es,23)
                for (a,b),v in A.items():
                    rem=full^v
                    for (c,d),w in B.items():
                        if rem&~w:continue
                        crt=lambda u,v:u+19*((v-u)*pow(19,-1,23)%23)
                        h=-crt(a,c)*pow(P,-1,437)%437
                        k=(crt(b,d)-2*n-12+h*P)*pow(P,-1,437)%437
                        N=n+k*(P//2);S=s+h*P;M=P*437
                        while 2*N<S+2000:N+=M//2
                        lo,hi=S-1,S+840
                        while not edges(M,N,lo,1):lo-=1
                        while not edges(M,N,hi,1):hi+=1
                        assert not edges(M,N,lo+1,hi-lo-1)
                        print('gap',N,lo,hi,hi-lo-1,edges(M,N,lo,1),edges(M,N,hi,1),flush=True)
                        return
def centers():
    for n in (6639326,127885451):
        for d in (6,12):
            for m in (n,n-d//2,n+d//2):
                for x in range(3,m,2):
                    y=2*m-d-x
                    if x+d<=y and all(prime(v) for v in [x,x+d,y,y+d]):
                        print('center',n,d,m,x,y,flush=True);break
if __name__=='__main__':centers();search()
