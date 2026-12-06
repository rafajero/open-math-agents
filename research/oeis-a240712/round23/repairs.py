from loss import *
def run():
    gap=np.flatnonzero(prime[:-6]&prime[6:])
    rows=[]
    for r in csv.DictReader((ROOT/'holdout.csv').open()):
        n=int(r['n'])
        if int(r['corrected_margin'])>=0:continue
        x=np.arange(2,n-17);u=mask[x];v=mask[2*n-18-x]
        ok=((u&10==10)&(v&14==14))|((v&10==10)&(u&14==14))
        winners=x[ok];anchor=int(winners[0]) if len(winners) else 0
        center=None
        for h in (0,6,12):
            a=gap[gap<=(2*n-h-6)//2];b=2*n-h-a
            # 2*n<=22000
            valid=prime[b]&prime[b+6]
            if valid.any():
                k=np.flatnonzero(valid)[0];center=(int(a[k]),int(b[k]),h);break
        rows.append(dict(n=n,mixed=anchor,center=str(center)))
    dump('repairs.csv',rows)
    print('repairs',len(rows),sum(r['mixed']!=0 for r in rows),sum(r['center']!='None' for r in rows),[r['n'] for r in rows if not r['mixed']][:10])
if __name__=='__main__':run()
