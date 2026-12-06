#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Chain {int rank=-1000000,x=0,l=0;};
bool better(const Chain&a,const Chain&b){return a.rank>b.rank || (a.rank==b.rank && (a.l<b.l || (a.l==b.l && a.x<b.x)));}
int main(){
 const int top=44010; vector<bool> prime(top,true),keep(top,true);prime[0]=prime[1]=false;
 for(int q=2;q*q<top;q++)if(prime[q])for(int j=q*q;j<top;j+=q)prime[j]=false;
 vector<int> primes;for(int q=2;q*q<top;q++)if(prime[q])primes.push_back(q);
 vector<uint64_t> factors(top);uint64_t small=0,mid=0;
 for(size_t j=0;j<primes.size();j++){int q=primes[j];uint64_t bit=1ULL<<j;if(q<=17)small|=bit;if(q<=31)mid|=bit;
 for(int v=2*q;v<top;v+=q){factors[v]|=bit;if(q<=17)keep[v]=false;}}
 vector<int> mask(top);for(int v=2;v+18<top;v++)for(int i=0;i<4;i++)mask[v]+=int(keep[v+6*i])<<i;
 int lut[16][16]={};for(int u=0;u<16;u++)for(int v=0;v<16;v++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i+j>=1&&i+j<=5&&(u>>i&1)&&(v>>j&1))lut[u][v]++;
 cout<<"n,blocks,old_margin,best,first,passing,sum_margin,sum_exact_margin,exact_best,winning_x\n";
 for(int n=301;n<=22000;n++){
 int r=n%5,a=(r==1||r==4)?37:17,b=(a==37)?10:5,C=(a==37)?27:(r==0?13:20);
 int w=int(sqrt(n)),last=n-18;vector<Chain> blocks((last-6)/w+1);Chain global;
 uint64_t cap=0;for(size_t j=0;j<primes.size()&&primes[j]*primes[j]<=2*n;j++)cap|=1ULL<<j;
 vector<int>s(last+1);for(int x=6;x<=last;x++)s[x]=lut[mask[x]][mask[2*n-18-x]];
 for(int x=6;x<=last;x++){
 int D=0;for(int l=1;l<=4 && x+6*(l-1)<=last;l++){
 D+=s[x+6*(l-1)];Chain ch{b*D-a*l-C,x,l};auto &blk=blocks[(x-6)/w];if(better(ch,blk))blk=ch;}}
 for(auto ch:blocks)if(better(ch,global))global=ch;
 int old=0,best=-1000,first=0,pass=0,total=0,exactTotal=0,exactBest=-1000,win=0;
 for(size_t h=0;h<blocks.size();h++){auto ch=blocks[h];int score=0,actual=0;
 for(int k=0;k<ch.l;k++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i+j>=1&&i+j<=5){
 int x=ch.x+6*k;auto f=(factors[x+6*i]|factors[2*n-18-x+6*j])&cap;
 if(f&small)continue;
 actual+=f==0;score+=1-((f&mid)?1:popcount(f));}
 int need=(a*ch.l+C)/b+1,m=score-need;total+=m;exactTotal+=actual-need;exactBest=max(exactBest,actual-need);
 if(m>best){best=m;win=ch.x;}if(ch.x==global.x&&ch.l==global.l)old=m;
 if(m>=0){pass++;if(!first)first=h+1;}}
 cout<<n<<','<<blocks.size()<<','<<old<<','<<best<<','<<first<<','<<pass<<','<<total<<','<<exactTotal<<','<<exactBest<<','<<win<<'\n';
 }}
