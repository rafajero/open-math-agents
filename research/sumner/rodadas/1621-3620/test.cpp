#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <string>
#include <iostream>
using namespace std;
int mv[21][128], q,w[4],deg[4],demand[4],a,b;
vector<int> types[3];
using Key=array<int,4>;
set<Key> keys;
void gen(int i){
 if(i==q){
  Key best{128,128,128,128};
  for(auto &m:mv){
   Key key{};for(int j=0;j<q;j++)key[j]=m[demand[j]];
   for(int j=0;j<q;j++)for(int k=j+1;k<q;k++)if(w[k]==w[j] && deg[k]==deg[j] && key[k]<key[j])swap(key[k],key[j]);
   best=min(best,key);
  }
  keys.insert(best);return;
 }
 for(int s=1;s<128;s++)if(__builtin_popcount((unsigned)s)==deg[i]){demand[i]=s;gen(i+1);}
}
int need[16],good[128][21][16],cnt[21][16];
// For each affine motion, check every nonempty subset of components.
// cnt is the cardinality of the union of the corresponding row lists.
bool solved(int depth){
 if(depth<need[(1<<q)-1])return false;
 for(int h=0;h<21;h++){
  bool ok=true;for(int s=1;s<(1<<q);s++)if(cnt[h][s]<need[s]){ok=false;break;}
  if(ok)return true;
 }
 return false;
}
// Treat a host prefix as soon as Hall holds for one motion. A full bad
// prefix is returned as an obstruction only to this restricted test.
bool dfs(int depth,int start){
 if(solved(depth))return true;
 if(depth==a+b)return false;
 int cost=depth<a?1:2;
 for(int i=start;i<(int)types[cost].size();i++){
  auto &v=good[types[cost][i]];
  for(int h=0;h<21;h++)for(int s=1;s<(1<<q);s++)cnt[h][s]+=v[h][s];
  bool r=dfs(depth+1,depth+1==a?0:i);
  for(int h=0;h<21;h++)for(int s=1;s<(1<<q);s++)cnt[h][s]-=v[h][s];
  if(!r)return false;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 q=stoi(argv[1]);a=stoi(argv[2]);b=stoi(argv[3]);int h=0;
 if(q<1 || q>4 || string(argv[4]).size()!=size_t(q) || string(argv[5]).size()!=size_t(q))return 2;
 for(int j=0;j<q;j++){w[j]=argv[4][j]-'0';deg[j]=argv[5][j]-'0';}
 for(int k:{1,2,4})for(int z=0;z<7;z++,h++)for(int s=0;s<128;s++)for(int x=0;x<7;x++)if(s>>x&1)mv[h][s]|=1<<((k*x+z)%7);
 for(int c=1;c<=2;c++)for(int r=1;r<128;r++)if(__builtin_popcount((unsigned)r)==7-c)types[c].push_back(r);
 for(int s=1;s<(1<<q);s++)for(int j=0;j<q;j++)if(s>>j&1)need[s]+=w[j];
 gen(0);int count=0;
 for(auto key:keys){
  for(int c=1;c<=2;c++)for(int r:types[c])for(int h=0;h<21;h++){
   int allowed=0;for(int j=0;j<q;j++)if((mv[h][key[j]]&r)==mv[h][key[j]])allowed|=1<<j;
   for(int s=1;s<(1<<q);s++)good[r][h][s]=(s&allowed)!=0;
  }
  if(!dfs(0,0)){cout<<"OPEN "<<keys.size()<<" "<<count<<endl;return 0;}
  ++count;
 }
 cout<<"PASS "<<count<<endl;
}
