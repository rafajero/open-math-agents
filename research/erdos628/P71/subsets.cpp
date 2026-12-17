#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using mask=__uint128_t;
int cnt(mask x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
struct Case{
 string name;
 int n=0,d=0;
 long long sets=0,cores=0,sharp=0,small=0,nontrivial=0,bigcore=0;
 int minGap=1000000,fullgap=0,minextra=1000000,maxD=0;
 mask a[25]{},b[25]{},g[25]{};
 void go(int start,int t,mask u,mask core,int mult,int add){
  if(t){
   ++sets;
   int sz=cnt(core);
   for(int j=0;j<=sz;j++){
    // Using all cores of the same size is equivalent for these numbers.
    int ways=1;for(int i=1;i<=j;i++) ways=ways*(sz-i+1)/i;
    cores+=ways;
    int l=(4-j)*t,h=cnt(u)-j,p=h?max(1,l/h):1;
    int target=d*t*(t-1);
    auto Z=[&](int k){return (t-2*k-1)*l+k*(k+1)*h;};
    int gap=Z(p)-target;
    assert(gap>=add && add>=mult && Z(p)<=Z(p+1) && (p<=1||Z(p)<=Z(p-1)));
    if(!j && t==n) fullgap=gap;
    if(t>1){
     nontrivial+=ways;
     if(j)bigcore+=ways;
     if(!gap)sharp+=ways;
     if(gap<p)small+=ways;
     maxD=max(maxD,j+1);minGap=min(minGap,gap);minextra=min(minextra,gap-add);
    }
   }
  }
  for(int i=start;i<n;i++)go(i+1,t+1,u|g[i],core&a[i]&b[i],mult+(a[i]!=b[i]),add+cnt(a[i]&~b[i]));
 }
 void read(){
  cin>>name>>n>>d;assert(n>0&&n<=24);
  for(int i=0;i<n;i++){
   for(mask* z:{a,b,g}){
    int m;cin>>m;
    while(m--){int v;cin>>v;assert(0<=v&&v<128);z[i]|=mask(1)<<v;}
   }
   assert(cnt(a[i])==4 && cnt(b[i])==4 && !((a[i]|b[i])&~g[i]));
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)
   assert(cnt(a[i]&~g[j])>=d && cnt(b[i]&~g[j])>=d);
  go(0,0,0,~mask(0),0,0);
  assert(sets==(1LL<<n)-1);
  cout<<name<<" "<<sets<<" "<<cores<<" "<<nontrivial<<" "<<bigcore<<" "<<maxD<<" "<<sharp<<" "<<small<<" "<<minGap<<" "<<minextra<<" "<<fullgap<<"\n";
 }
};
int main(){int n;cin>>n;while(n--){Case c;c.read();}}
