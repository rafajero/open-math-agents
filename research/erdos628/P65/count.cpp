// P65. Unlabelled proper partitions of the induced M^3(K2) in M^3(K3).
#include <cstdint>
#include <vector>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
using namespace std;
using U=uint32_t;
using Count=uint64_t;
U adj[31], D, I;
vector<int> seq,idx;
int n=3;
U color[5];
Count bins[256][6]={},full[256]={},solos[8]={},ports[8]={};
int exampleColors[8][31];
bool found[8]={};
void edge(int i,int j){adj[i]|=U(1)<<j;adj[j]|=U(1)<<i;}
void build(){
  edge(0,1); edge(1,2); edge(0,2);
  I=1;
  for(int step=0;step<3;step++){
    for(int i=0;i<n;i++){
      for(int j=0;j<n;j++)if((adj[i]>>j)&1)edge(n+i,j);
      edge(2*n,n+i);
    }
    I|=I<<n;n=2*n+1;
  }
  D=((U(1)<<n)-1)^I;
  for(int i=0;i<n;i++)if((I>>i)&1){idx.push_back(i);assert(!(adj[i]&I));}
  assert(idx.size()==8 && n==31 && popcount(D)==23);
}
void record(){
  int blocked=0, seen=0;
  for(int j=0;j<8;j++){
    int deg=0;
    for(int c=0;c<5;c++)deg+=!!(adj[idx[j]]&color[c]);
    if(deg==5)blocked|=1<<j;
    if(j==0)seen=deg;
  }
  assert(blocked!=0 && seen>=2);
  ++bins[blocked][seen];
  if(has_single_bit((unsigned)blocked)){
    int j=countr_zero((unsigned)blocked);
    if(!found[j]){
      found[j]=true;
      for(int v:seq)for(int c=0;c<5;c++)if((color[c]>>v)&1)exampleColors[j][v]=c;
    }
    if(j>0){ports[j]++;solos[j]+=5-seen;}
  }
}
void visit(int k, int used){
  if(k==int(seq.size())){assert(used==5);record();return;}
  int v=seq[k];
  for(int c=0;c<min(5,used+1);c++)if(!(color[c]&adj[v])){
    color[c]|=U(1)<<v;
    visit(k+1,max(used,c+1));
    color[c]^=U(1)<<v;
  }
}
int main(int argc,char**){
  build();
  U left=D;
  while(left){
    int best=-1,bs=-1;
    for(int v=0;v<n;v++)if((left>>v)&1){
      int s=100*popcount(adj[v]&(D^left))+popcount(adj[v]&D);
      if(argc>1)s=100*popcount(adj[v]&D)+popcount(adj[v]&(D^left));
      if(s>=bs){bs=s;best=v;}
    }
    seq.push_back(best);left^=U(1)<<best;
  }
  visit(0,0);
  for(int j=0;j<8;j++){
    assert(found[j]);cout<<"w "<<j<<" "<<idx[j]<<" ";
    for(int i=0;i<n;i++)if((D>>i)&1)cout<<exampleColors[j][i];
    cout<<"\n";
  }
  for(int b=0;b<256;b++)for(int k=2;k<=5;k++)if(bins[b][k])cout<<"b "<<b<<" "<<k<<" "<<bins[b][k]<<"\n";
}
