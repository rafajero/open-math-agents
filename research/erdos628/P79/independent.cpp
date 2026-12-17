// Independent exhaustive check in the original input order.
// No lookahead. Prune only when the cost incurred already reaches the witness.
#include <cassert>
#include <fstream>
#include <iostream>
#include <bit>
#include <vector>
using namespace std;
int n,q[12],a[12],b,cost[12][12][4][4];
vector<int> S[12];
void check(int i,int v){
 if(v>=b)return;
 if(i==n){cerr<<"smaller assignment found\n";exit(2);}
 for(int j=0;j<4;j++){a[i]=j;int s=v;for(int t=0;t<i;t++)s+=cost[t][i][a[t]][j];check(i+1,s);}
}
int main(){
 ifstream f("charges");int m,z=0;
 while(cin>>n>>m){
   for(int i=0;i<n;i++)S[i].clear();
   for(int h=0;h<=m;h++){int t=31;if(h<m)cin>>t;
    for(int i=0;i<n;i++)if(t>>i&1)S[i].push_back(h);}
   for(int j=0;j<3;j++){
    int k,t;cin>>k;while(k--){cin>>t;for(int i=0;i<n;i++)if(t>>i&1)q[i]=t;}
   }
   int row;f>>row>>b;assert(row==n&&b>0);
   int count=0;
   for(int i=0;i<n;i++){assert(S[i].size()==4);int h;f>>h;a[i]=0;
    while(a[i]<4&&S[i][a[i]]!=h)a[i]++;assert(a[i]<4);
    for(int j=0;j<i;j++){
     auto has=[](int r,int c){for(int y:S[r])if(y==c)return true;return false;};
     int shared=0;for(int c:S[i])shared+=has(j,c);
     for(int u=0;u<4;u++)for(int v=0;v<4;v++){
      int x=S[j][u],y=S[i][v];
      cost[j][i][u][v]= x==y ? (shared>=2) : has(i,x)||has(j,y);
     }
     count+=cost[j][i][a[j]][a[i]];
    }
   }
   assert(b==count);check(0,0);z++;
 }
 int r;assert(!(f>>r));cout<<z<<" checked\n";
}
