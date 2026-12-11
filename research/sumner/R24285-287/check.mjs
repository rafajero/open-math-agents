// node check.mjs > checks.jsonl. Structural and arithmetic checks, no tournament enumeration.
const check = b => { if (!b) throw Error("failed bound") }
for(let k=4;k<=15;k++) for(let t=1;t<=40;t++){
  const m=3*t+1,n=7*k*m+6,j=5*k*m+5,u=n-1,g=7*m+11,e=Math.floor(k*m/2)+3
  const d=Math.max(0,7*t-14)
  check(2*g<=j+2 && 2*(u+e)<=3*j+1 && u-j+1>=4*m-2 && ((d+12<=e+1) === (k>=5 || t<=8)))
  const sizes=[...Array(k-2).fill(7*m),7*t,7*t,7*t,1]
  const space=u-7*m+d
  check(sizes.every(s=>sizes.filter(z=>z>=s).reduce((a,b)=>a+b,0)+Math.max(0,s-2)<=space))
  console.log(JSON.stringify({pass:1,k,t,n,d,space,external:d+12<=e+1,ok:true}))
}
for(let n=10;n<=64;n++) for(let j=1;j<=n-2;j++) for(let s=j;s<=Math.min(n-2,2*j+1);s++){
  if(2*n>s+2*j+8) continue
  let cases=0
  for(let w=Math.max(1,s+j+5-n);w<=j;w++){
    const u=n+j-1-w
    check(2*(n-w-1)-2<=u && 2*n<=3*s+8)
    cases++
  }
  console.log(JSON.stringify({pass:2,n,j,s,cases,ok:true}))
}
for(let h=5;h<=60;h++) for(let b=0;b<=h;b++){
  const j=5*h+b,n=7*h+3*b-1,E=3*(h-b),M=b?9:6
  check(3*n+E<=5*j+9 && Math.floor(n/2)+M<=j+4)
  let cases=0
  for(let x=0;x<=h-b;x++) for(let y=0;y<=b;y++){
    const w=5*x+6*y
    if(n+w<2*j+4) continue
    const u=n+j-1-w
    for(const reverse of [false,true]){
      let L=0
      for(const [count,cost] of (reverse?[[y,9],[x,6]]:[[x,6],[y,9]])){
        for(let a=0;a<count && 2*(n-L)-2>u;a++) L+=cost
      }
      check(L<=j+3 && 2*(n-L)-2<=u)
    }
    cases++
  }
  console.log(JSON.stringify({pass:3,h,b,j,n,E,M,cases,ok:true}))
}