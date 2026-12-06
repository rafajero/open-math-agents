// Direct enumeration of all subsets of productive types. Independently check
// each reported orbit and the three singleton-component repair at t=11.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
static int pop(int s){return __builtin_popcount(static_cast<unsigned>(s));}
static int price(int s){return 7-pop(s);}
static void require(bool b){if(!b)throw runtime_error("invariant failed");}
static vector<int> rows(7), quart, sext, productive, legal;
static array<int,128> kills{};
static set<vector<int>> cores;
static void search_core(int start,int budget,int covered,vector<int>& g){
    if(covered==(1<<14)-1){
        for(auto s:g){
            int other=0;for(auto t:g)if(s!=t)other|=kills[t];
            if(other==covered)return;
        }
        cores.insert(g);return;
    }
    for(int j=start;j<(int)productive.size();j++){
        int s=productive[j];
        if(price(s)>budget || (covered|kills[s])==covered)continue;
        if(any_of(g.begin(),g.end(),[s](int t){return !(s&t);}))continue;
        g.push_back(s);search_core(j+1,budget-price(s),covered|kills[s],g);g.pop_back();
    }
}
static int permute(int s,int a,int b){
    int out=0;for(int i=0;i<7;i++)if(s>>i&1)out|=1<<((a*i+b)%7);
    return out;
}
static vector<int> parse(const string& s){
    vector<int> out;istringstream f(s);string el;
    while(getline(f,el,','))out.push_back(stoi(el));return out;
}
static void fill(int i,int budget,vector<int>& g,set<vector<int>>& all){
    if(!budget){auto key=g;sort(key.begin(),key.end());all.insert(key);return;}
    for(int j=i;j<(int)legal.size();j++){
        int s=legal[j];
        if(price(s)>budget || any_of(g.begin(),g.end(),[s](int t){return !(s&t);}))continue;
        g.push_back(s);fill(j,budget-price(s),g,all);g.pop_back();
    }
}
static vector<array<int,3>> triples;
static long long tripleChecks=0, usedMotion=0;
static void three_singletons(const vector<int>& g){
    // Precomputed neighbour lists of positive slots for each boundary mask,
    // and all their simultaneous relabelings. Test Hall on three singleton rows.
    int nb[128]={};for(int d=0;d<128;d++)for(int j=0;j<(int)g.size();j++)
        if((d&g[j])==d)nb[d]|=1<<j;
    for(auto v:triples){
        bool ok=false;int trials=0;
        for(int a:{1,2,4}){
            for(int b=0;b<7;b++){
                trials++;
                int x=nb[permute(v[0],a,b)],y=nb[permute(v[1],a,b)],z=nb[permute(v[2],a,b)];
                if(x&&y&&z&&pop(x|y)>=2&&pop(y|z)>=2&&pop(z|x)>=2&&pop(x|y|z)>=3){ok=true;break;}
            }
            if(ok)break;
        }
        require(ok);tripleChecks++;usedMotion+=(trials>1);
    }
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    for(int i=0;i<7;i++)for(int d:{1,2,4})rows[i]|=1<<((i+d)%7);
    for(int z=1;z<128;z++){
        if(pop(z)!=4&&pop(z)!=6)continue;
        bool good=true;for(int i=0;i<7;i++)if(!(z>>i&1)&&2*pop(rows[i]&z)<pop(z))good=false;
        if(good)(pop(z)==4?quart:sext).push_back(z);
    }
    for(int s=1;s<127;s++){
        if(any_of(rows.begin(),rows.end(),[s](int a){return !(a&s);}))continue;
        legal.push_back(s);
        for(int j=0;j<(int)quart.size();j++)if(pop(s&quart[j])<2)kills[s]|=1<<j;
        if(kills[s])productive.push_back(s);
    }
    require(quart.size()==14&&sext.size()==7);
    vector<int> g;search_core(0,25,0,g);
    set<vector<int>> all;
    for(auto core:cores){int sum=0;for(int s:core)sum+=price(s);fill(0,25-sum,core,all);}
    const size_t initial=all.size();
    for(int x=1;x<128;x++)for(int y=x;y<128;y++)for(int z=y;z<128;z++)
        if(pop(x)+pop(y)+pop(z)<=7)triples.push_back({x,y,z});
    for(int n:{8,9,10,11,7}){
        ifstream f(string(argv[1])+"/t"+to_string(n)+".tsv");require(f.good());
        string line;getline(f,line);int count=0;
        while(getline(f,line)){
            istringstream in(line);string types,six;int orbitSize;in>>types>>six>>orbitSize;
            auto v=parse(types);require((int)v.size()==n);
            vector<int> left;
            for(int z:sext)if(all_of(v.begin(),v.end(),[z](int s){return pop(z&s)>=3;}))left.push_back(z);
            require(left==(six=="-"?vector<int>{}:parse(six)));
            set<vector<int>> orb;
            for(int a:{1,2,4})for(int b=0;b<7;b++){
                vector<int> re;for(int s:v)re.push_back(permute(s,a,b));sort(re.begin(),re.end());orb.insert(re);
            }
            require(v==*orb.begin()&&(int)orb.size()==orbitSize);
            for(const auto& w:orb)require(all.erase(w)==1);
            vector<int> cost;for(int s:v)cost.push_back(price(s));sort(cost.begin(),cost.end());
            if(n==9)require(cost[0]<=2);
            if(n==10)require(cost[1]==1);
            if(n==11){require(cost[3]==1);three_singletons(v);}
            count++;
        }
        cout<<"audited orbit representatives t="<<n<<" "<<count<<endl;
    }
    require(all.empty());
    cout<<"independent minimal quartet covers "<<cores.size()<<", exact labelled multisets "<<initial<<endl;
    cout<<"three singletons: "<<triples.size()<<" boundary triples per host, "<<tripleChecks<<" verified, "<<usedMotion<<" used a nonidentity motion"<<endl;
}
