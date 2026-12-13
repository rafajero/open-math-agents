// Run with node check.js > tests.csv. No graph enumeration.
function budgets(write) {
  const check = ok => { if(!ok)throw new Error("budget failure") }
  write(['family','key','values...','covered'])
  for(let c=1;c<=4096;c++)for(const extra of [7,8]){
    const b=2*c+extra,d=b+c,t=2*b-2
    const m=c===1?2*d-1:d<=22?2*d-2:d<=50?2*d-3:d<=110?2*d-4:Math.floor((238*d-259)/120)
    check(t+1<=m)
    if(d>=111){
      const u=m-17,x=u-2*b+3,y=16*(u-b-2*c+2)-33
      check(4*x>=u && y>=4*u && 18*x*y>17*u*(u-1))
    }else if(d>=23){
      for(const [s,z] of (d<=50?[[b,c]]:[[b,c],[c,b]])){
        const k=d<=50?4:7
        check(m<k*s && 2*s+k<=m+3 && m-s<=254 && s+k+6+2*z-2<=m)
      }
    }
    let L=4*d,i=0
    for(;i<7;i++){
      const u=i<(c===1?2:3)?2*d:m
      check(u<=L && (i<=3 || i<=4 && c>=3 || i<=6 && c>=9))
      L=Math.floor((L+u-2)/2)
      if(L+i+1<=2*d+2)break
    }
    check(i<7)
    write(['chain',b+'-'+c,c,b,d,m,i+1,L,1])
  }
  for(let e=2;e<=18;e++)for(let b=2;b<=20-e;b++)
    for(let f=0;f<=20-e-b;f++)for(let c=0;c<=20-e-b-f;c++){
      const n=e+b+f+c+1
      const old=+(b<=f+2*c+6 && e<=c+2*f+6)
      const now=+(b<=f+2*c+(c?8:6) && e<=c+2*f+(f?8:6))
      check(old<=now)
      write(['profile',[e,f,b,c].join('-'),e,f,b,c,n,old,now])
    }
  for(let c=1;c<=100;c++){
    const b=2*c+9,a=b+c,h=2*b-6,I=2*(a+b+c)-1-h
    check(I+1===2*(a+c+4)-2 && I-b+1===2*a-3)
    write(['limit',c,c,b,h,I,I-b+1,2*a-2,0])
  }
}
if(process.argv.includes('--sql')){
  console.log('BEGIN;')
  budgets(([t,k,...v])=>{
    if(t!=='family') console.log("INSERT OR REPLACE INTO r24318_diagnostics VALUES ('"+t+"','"+k+"','"+JSON.stringify(v)+"',"+v.at(-1)+");")
  })
  console.log("COMMIT; SELECT family,count(*),sum(covered) FROM r24318_diagnostics GROUP BY family; PRAGMA integrity_check;")
}else budgets(row=>console.log(row.join(',')))
