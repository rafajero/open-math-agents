from loss import *
def audit():
    m=smallmask(17);rows=[]
    for n in range(301,11001):
        if n in (2014,2284):continue
        a,b,C=constants(n);x,L=choose(n,m)
        D,S,first,raw,corr=factors(n,x,L,17);need=(a*L+C)//b+1
        rows.append(dict(n=n,x=x,L=L,D=D,S=S,need=need,actual_margin=S-need,raw_margin=D-sum(raw.values())-need,corrected_margin=D-corr-need))
    dump('holdout.csv',rows)
    for key in ('actual_margin','raw_margin','corrected_margin'):
        miss=[r for r in rows if r[key]<0]
        print(key,len(miss),miss[:1],[(k,min(r[key] for r in rows if r['n']%5==k)) for k in range(5)])
    print('borderline',sum(r['actual_margin']==-1 for r in rows))
if __name__=='__main__':audit()
