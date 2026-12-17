#include <bits/stdc++.h>
using namespace std;
using L=long long;using V=vector<int>;using A=array<int,3>;
L packv[8192],vis[14],res[14],low5=(1LL<<15)-1;
int pop(int x){return __builtin_popcount(x);}
int nseed;
ofstream f("leaves");
bool exact(int target, const V &x){
 if(!target)return true;
 for(int v:x)if((v&target)==v && (v&-target&target) && exact(target^v,x))return true;
 return false;
}
void go(int n,V &r, array<V,3>&q,L last){
 int all=(1<<n)-1; int m=r.size(),d[13]={},c4=0,shortage=0;
 V x;for(auto &b:q)for(int a:b){
  x.push_back(a);
  for(int i=a;i;i&=i-1)d[__builtin_ctz(i)]+=pop(a);
 }
 int hi=13,lo=n,sum=0;
 for(int i=0;i<n;i++){hi=min(hi,(i<5?17:16)-d[i]);sum+=d[i];}
 for(int a:r){shortage+=max(0,3-pop(a));c4+=pop(a)==4;lo=max(lo,n+3-pop(a));}
 if(lo>hi || shortage>4*(hi-n))return;
 bool some=false;
 for(int t=lo;t<=hi;t++){
  int u=max(m,t-1),k=4*t-5-3*u;
  if(k<c4 || (m<u && t-n<3) || 25+9*u+7*k-t*t<sum+3*(t-n))continue;
  some=true;break;
 }
 if(!some)return;
 for(int v:r)if(!exact(all^v,x))return;
 if(!exact(all^31,x))return;
 vis[n]++;
 if(!shortage && n>=6){
  res[n]++;f<<n<<" "<<m;
  for(int a:r)f<<" "<<a;
  for(auto &b:q){f<<" "<<b.size();for(int a:b)f<<" "<<a;}
  f<<"\n";
 }
 if(n>=hi)return;
 // the same binary masks can occur in different colour strips
 unordered_multimap<L,A> sets;
 for(auto &b:q)b.push_back(0);
 for(int a:q[0])for(int b:q[1])for(int c:q[2]){
  if((a&b&c)||((a&31)&&(b&31)&&(c&31)))continue;
  if(n+4+pop(a)+pop(b)+pop(c)>16)continue;
  L w=packv[a]+packv[b]+packv[c];if((w&low5)<last)continue;
  sets.emplace(w+packv[all],A{a,b,c});
 }
 for(auto &b:q)b.pop_back();
 if(sets.empty())return;
 V pool;for(int a:r)if(pop(a)<4)pool.push_back(a);
 int k=pool.size();pool.resize(k+4);
 for(int a=0;a<=k;a++){
  if(a&&pool[a]==pool[a-1])continue;
  for(int b=a+1;b<=k+1;b++){
   if(b>a+1&&pool[b]==pool[b-1])continue;
   for(int c=b+1;c<=k+2;c++){
    if(c>b+1&&pool[c]==pool[c-1])continue;
    int miss=all^(pool[a]|pool[b]|pool[c]);
    if(pop(miss)>3)continue;
    for(int d=c+1;d<=k+3;d++){
     if((d>c+1&&pool[d]==pool[d-1]) || (miss&pool[d])!=miss)continue;
     L sig=packv[pool[a]]+packv[pool[b]]+packv[pool[c]]+packv[pool[d]];
     auto rr=sets.equal_range(sig);
     for(auto j=rr.first;j!=rr.second;j++){
      V w=r;auto z=q;
      for(int t:{a,b,c,d}){
       if(!pool[t])w.push_back(1<<n);
       else *find(w.begin(),w.end(),pool[t])|=1<<n;
      }
      sort(w.begin(),w.end());
      for(int i=0;i<3;i++){
       int t=j->second[i];
       if(!t)z[i].push_back(1<<n);
       else *find(z[i].begin(),z[i].end(),t)|=1<<n;
      }
      go(n+1,w,z,(sig-packv[all])&low5);
     }
    }
   }
  }
 }
}
int main(){
 for(int i=1;i<8192;i++)packv[i]=packv[i&(i-1)]+(1LL<<(3*__builtin_ctz(i)));
 int m;
 while(cin>>m){
  V r(m);for(int &a:r)cin>>a;
  array<V,3> q;for(auto &b:q){int k;cin>>k;b.resize(k);for(int &v:b)cin>>v;}
  go(5,r,q,0);
  if(++nseed%10==0){cerr<<nseed<<" ";for(int i=6;i<=13;i++)cerr<<vis[i]<<"/"<<res[i]<<" ";cerr<<endl;f.flush();}
 }
 cerr<<nseed<<" ";for(int i=6;i<=13;i++)cerr<<vis[i]<<"/"<<res[i]<<" ";cerr<<endl;
}
