// Node.js, no dependencies. Write the rows to stdout, summary to stderr.
// The recurrence uses D as an upper bound for |G|. Both costs increase with this replacement.
function verify(){
 const result=[],cache=new Map();
 function solve(N,c,e){
  let key=[N,c,e].join('/'); if(cache.has(key))return cache.get(key);
  let worst=-1,arg;
  for(let D=N;D<=2*N-1;D++){
   let a=2*N-1-D,best=Infinity,choice;
   for(let t=0;t<=Math.min(45,Math.floor(2*N/c));t++){
    for(let h=0;h<=12;h++){
     const cost=a+Math.max(0,(t+h)*c+e+Math.floor(D/2**h)-N);
     if(cost<best){best=cost;choice=[t,h,a]}
    }
    const next=a-Math.max(0,Math.ceil(a*(a+1-2*e)/(2*D)));
    if(next===a)break; a=next;
   }
   if(best>worst){worst=best;arg=[D,...choice]}
  }
  cache.set(key,[worst,arg]);return [worst,arg];
 }
 for(const q of Array.from({length:174},(_,u)=>u+26))for(let i=0;i<=15;i++)for(let j=0;j<=15;j++){
  const m=Math.ceil(((i>=4?2*i+1:0)+(j>=5?2*j-1:0))/2), b=62+2*q+i+j,N=2*b+108,B=4*q+120;
  if(N-1-m-(i*(i+1)+j*(j+1))/2>=B)continue;
  const c=i+j+1,e=Math.max(0,2*i-1)+Math.max(0,2*j-1);
  const [loss,arg]=solve(N,c,e);
  if(2*b-2+1+i+j>N)throw Error("first pool");
  result.push([q,i,j,N+1,loss,N-1-B,N-1-B-loss,...arg]);
 }
 return result
}
const rows=verify();
const checks=rows.reduce((a,r)=>a+r[3]-1,0);
if(rows.length!==8352 || checks!==6102528 || Math.min(...rows.map(r=>r[6]))!==9)throw Error("audit");
const old=rows.filter(r=>[26,50,100].includes(r[0]));
if(old.length!==144 || old.reduce((a,r)=>a+r[3]-1,0)!==74208)throw Error("R24307");
console.log("q,i,j,n,loss,available,slack,D,t,h,uncovered");
for(const row of rows)console.log(row.join(","));
console.error(JSON.stringify({profiles:rows.length,profileDegreePairs:checks,previous:old.length,minSlack:9}));

function audit(rows) {
 let buckets=0, min=1e6;
 const cache=new Map();
 for(const row of rows) {
   const [q,i,j,n]=row, N=n-1, c=i+j+1, e=2*c-4;
   if(i<1||j<1||N!==232+4*q+2*(i+j)) throw Error("profile");
   const key=N*100+c;
   if(!cache.has(key)){
    let worst=0;
    for(let lo=N;lo<2*N;lo+=4){
     const hi=Math.min(2*N-1,lo+3);
     let a=2*N-1-lo, cost=N;
     for(let t=0;t<=40;t++){
       for(let h=1;h<=9;h++){
         const base=Math.max(N,(t+h)*c+e+Math.floor(hi/2**h));
         cost=Math.min(cost,base-N+a);
       }
       const z=a*(2*hi+2*e-1-a);
       const next=Math.min(a, Math.floor(z/(2*hi)));
       if(next===a)break;
       a=next;
     }
     worst=Math.max(worst,cost);
     buckets++;
    }
    cache.set(key,worst)
   }
   min=Math.min(min,N-1-(4*q+120)-cache.get(key));
 }
 return {buckets,min};
}
const independent=audit(rows);
if(independent.min!==9||independent.buckets!==350697)throw Error("interval check");
console.error(JSON.stringify(independent));
