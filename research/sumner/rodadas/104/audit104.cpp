// Directly examine terminal seven-subsets; no deletion recurrence or canonical
// graph code is used here. Positive witnesses list the input vertex at each color.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using P=array<int,7>;
static bool paley(int x,int y){return (22>>( (7+y-x)%7))&1;}
static U one(int i){return U(1)<<i;}
static vector<P> permutations7(){P p={0,1,2,3,4,5,6};vector<P> v; do{v.push_back(p);}while(next_permutation(p.begin(),p.end()));return v;}
static U mapped(const vector<int>& es,const P& p){U m=0;for(int e:es)m|=one(7*p[e/7]+p[e%7]);return m;}
int main(int argc,char** argv){
 if(argc!=2)return 2;
 auto perm=permutations7();ifstream catalog(argv[1]);int good,id,k,t;
 vector<vector<int>> shapes,mins(13);vector<int> expected;
 while(catalog>>good>>id>>k){vector<int> es(k);for(int& e:es)catalog>>e;shapes.push_back(es);expected.push_back(good);if(id)mins[id-1]=es;}
 if(shapes.size()!=554)throw runtime_error("catalog");
 vector<vector<U>> forbidden(13);
 for(int i=0;i<13;i++) for(auto& p:perm)forbidden[i].push_back(mapped(mins[i],p));
 unordered_map<U,int> bad;
 for(size_t i=0;i<shapes.size();i++){
  const auto& es=shapes[i];bool embeds=false;
  for(auto& p:perm){bool ok=true;for(int e:es)if(!paley(p[e/7],p[e%7])){ok=false;break;}if(ok){embeds=true;break;}}
  if(embeds!=bool(expected[i]))throw runtime_error("catalog disagreement");
  if(embeds)continue;
  U m=mapped(es,perm[0]);int spec=0;
  for(int j=0;j<13;j++)for(auto f:forbidden[j])if((f&m)==f){spec|=1<<j;break;}
  if(!spec)throw runtime_error("unexplained obstruction");
  for(auto& p:perm)bad[mapped(es,p)]=spec;
 }
 int n,neg;long long graphs=0,valid=0,failed=0,visited=0;
 vector<vector<pair<int,P>>> sets(22);
 for(n=7;n<=21;n++){for(int m=127;m<(1<<n);){P vertices;int bits=m;
  for(int i=0;i<7;i++){vertices[i]=__builtin_ctz(bits);bits&=bits-1;}
  sets[n].push_back({m,vertices});int x=m&-m,y=m+x;m=y+(((m^y)/x)>>2);
 }}
 while(cin>>n>>neg>>k){vector<int> rows(n);for(int i=0;i<k;i++){cin>>t;rows[t/n]|=1<<(t%n);}
   bool found=false;P cert{};int cases=0,spectrum=0;
   for(const auto& [mask,vs]:sets[n]){int spill=0;
    for(int x:vs)spill|=rows[x];if(spill&~mask)continue;
    cases++;U m=0;vector<int> es;
    for(int i=0;i<7;i++){int adj=rows[vs[i]];for(int j=0;j<7;j++)if((adj>>vs[j])&1){m|=one(7*i+j);es.push_back(7*i+j);}}
    auto it=bad.find(m);if(it!=bad.end()){spectrum|=it->second;continue;}
    for(auto& p:perm){bool ok=true;for(int e:es)if(!paley(p[e/7],p[e%7])){ok=false;break;}
      if(ok){for(int i=0;i<7;i++)cert[p[i]]=vs[i];found=true;break;}}
    if(!found)throw runtime_error("missing positive witness");break;
   }
   if(found==bool(neg))throw runtime_error("source deletion disagrees with direct seven-subset audit");
   cout<<int(found)<<' '<<cases<<' '<<spectrum;if(found)for(int v:cert)cout<<' '<<v;cout<<'\n';
   graphs++;valid+=found;failed+=!found;visited+=cases;
 }
 cerr<<graphs<<" labelled extensions checked, "<<valid<<" positive, "<<failed<<" negative; "<<visited<<" terminal subsets inspected.\n";
}
