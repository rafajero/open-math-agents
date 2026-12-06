"""Exhaustive small catalogues; both scanning directions and clipped complements."""
from itertools import combinations
def run():
    cases=0
    for size in range(9):
        for C in combinations(range(2,10),size):
            for K in range(1,5):
                rows={n:[v for v in C if v>=n][:K] for n in range(1,10)}
                rows={n:[v for v in row if 2*n-v>=2] for n,row in rows.items()}
                fibres={q:[n for n in rows if q in rows[n]] for q in C}
                for i,q in enumerate(C):
                    prev=C[i-K] if i>=K else 0
                    lo=max(prev+1,(q+3)//2)
                    exact=list(range(lo,q+1))
                    assert exact==fibres[q]
                pairs=sum(map(len,fibres.values()))
                assert pairs==sum(map(len,rows.values()))<=9*K
                cases+=1
    print('catalogue/rank combinations:',cases)
if __name__=='__main__':run()
