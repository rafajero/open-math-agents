// P79. Minimize the number of row pairs with a forced disagreement.
// Only non-anchor names. A mixture with anchor gives at least n-1 pairs.
#include <iostream>
#include <algorithm>
#include <bit>
#include <cassert>
using namespace std;
int n,m,best,F[14],v[14],w[14],order1[14],a[14],saved[14],nc[14],dist1[14];
bool bad(int i,int j){
 int common=F[i]&F[j];
 return ((a[i]|a[j])&common) && !(a[i]==a[j] && common==a[i]);
}
void dfs(int t,int cost){
 if(cost>=best)return;
 if(t==n){best=cost;copy(a,a+n,saved);return;}
 int i=order1[t];
 for(int b=F[i];b;b&=b-1){
  a[i]=b&-b;
  int c=cost;
  for(int j=0;j<t;j++)c+=bad(i,order1[j]);
  if(c>=best)continue;
  int l=c;
  for(int j=t+1;j<n&&l<best;j++){
   int u=order1[j],low=99;
   for(int z=F[u];z;z&=z-1){
    a[u]=z&-z; int k=0;
    for(int r=0;r<=t;r++) k+=bad(u,order1[r]);
    low=min(k,low);if(!low)break;
   }
   l+=low;
  }
  if(l<best) dfs(t+1,c);
 }
}
int main(){
 while(cin>>n>>m){
  fill(F,F+n,0);
  for(int i=0;i<=m;i++){
   int x=31;if(i<m)cin>>x;
   for(int j=0;j<n;j++)if(x>>j&1)F[j]|=(1<<i);
  }
  for(int i=0;i<3;i++){int u,x;cin>>u;while(u--)cin>>x;}
  for(int i=0;i<n;i++){
   order1[i]=i;dist1[i]=0;assert(popcount(unsigned(F[i]))==4);
   for(int j=0;j<n;j++)dist1[i]+=popcount(unsigned(F[i]&F[j]))>1;
  }
  stable_sort(order1,order1+n,[](int i,int j){return dist1[i]>dist1[j];});
  best=100;dfs(0,0);
  cout<<n<<" "<<best;
  for(int i=0;i<n;i++)cout<<" "<<countr_zero(unsigned(saved[i]));
  cout<<"\n";
 }
}
