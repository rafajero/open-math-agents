// Exact branching over as-yet unoriented exterior pairs. A successful leaf
// exhibits a reserve valid for every completion of that partial tournament.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Bits=uint64_t;
static int pc(Bits x){return __builtin_popcountll(x);}
struct Need{Bits yes,no;int d;};
struct Reserve{int sites;vector<Need> tests;};
struct Solver{
 vector<int> types;
 int t,cap,cheap;
 vector<Reserve> candidates;
 Bits badOrientation=0;
 long long nodes=0;
 vector<int> proof;
 int parents[7]={22,44,88,49,98,69,11};
 Solver(vector<int> g,int k,int ignore):types(g),t(g.size()),cap(k),cheap(ignore){
  if(t*(t-1)/2>63)throw runtime_error("too many exterior bits");
  for(int p=0;p<128;p++)for(int e=0;e<(1<<t);e++){
   int size=pc(p)+pc(e),j=size/2;
   if((size!=4&&size!=6)||pc(p)<j||pc(e)>cap||(cheap>=0&&(e>>cheap&1)))continue;
   bool ok=true;
   for(int i=0;i<7&&ok;i++)if(!(p>>i&1)){
    int c=pc(parents[i]&p);
    for(int w=0;w<t;w++)if((e>>w&1)&&!(types[w]>>i&1))c++;
    if(c<j)ok=false;
   }
   if(!ok)continue;
   Reserve r{p+(e<<7),{}};
   for(int i=0;i<t&&ok;i++)if(!(e>>i&1)){
    int d=j-pc(types[i]&p);
    if(d<=0)continue;
    if(d>pc(e)||i==cheap){ok=false;break;}
    Need n{0,0,d};
    for(int w=0;w<t;w++)if(e>>w&1){
     int a=min(i,w),b=max(i,w);
     Bits bit=Bits(1)<<(a*(2*t-a-1)/2+b-a-1);
     (i<w?n.yes:n.no)|=bit;
    }
    r.tests.push_back(n);
   }
   if(ok)candidates.push_back(r);
  }
 }
 bool solve(Bits yes=0,Bits no=0){
  nodes++;
  int best=1000;Bits branch=0;
  for(const auto& r:candidates){
   int need=0;Bits opts=0;
   for(const auto& v:r.tests){
    int gap=v.d-pc((v.yes&yes)|(v.no&no));
    if(gap<=0)continue;
    Bits free=(v.yes|v.no)&~(yes|no);
    if(pc(free)<gap){need=1000;break;}
    need+=gap;
    if(!opts)opts=free;
   }
   if(!need){proof.push_back(r.sites);return true;}
   if(need<best){best=need;branch=opts;}
  }
  if(!branch){badOrientation=yes;return false;}
  Bits bit=branch&-branch;
  proof.push_back(-1-__builtin_ctzll(bit));
  return solve(yes|bit,no)&&solve(yes,no|bit);
 }
};
int main(int argc,char**){
 string line;
 while(getline(cin,line)){
  istringstream in(line);int cap,cheap,t;
  if(!(in>>cap>>cheap>>t))continue;
  vector<int> g(t);for(auto& s:g)in>>s;
  Solver solver(g,cap,cheap);bool ok=solver.solve();
  cout<<ok<<" "<<solver.nodes<<" "<<solver.badOrientation;
  if(argc>1&&ok)for(int key:solver.proof)cout<<" "<<key;
  cout<<'\n';
 }
}
