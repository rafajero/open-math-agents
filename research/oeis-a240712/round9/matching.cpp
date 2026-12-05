// Count all old windows and all 17^2 extensions at length 234.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
constexpr int P=30030,Q=17;
struct Candidate{int x, rights;};
using Graph=array<int,Q>;
bool augment(int u,const Graph& g,array<int,Q>& owner,int& used){
    int remaining=g[u]&~used;
    while(remaining){
        int bit=remaining&-remaining, v=countr_zero((unsigned)bit);
        remaining-=bit;
        if(used&bit) continue;
        used|=bit;
        if(owner[v]<0 || augment(owner[v],g,owner,used)){owner[v]=u; return true;}
    }
    return false;
}
bool five(const Graph& g){
    array<int,Q> owner; owner.fill(-1);
    int size=0;
    for(int u=0;u<Q;++u) if(g[u]){
        int used=0;
        if(augment(u,g,owner,used) && ++size==5) return true;
    }
    return false;
}
int blockedLifts(const Graph& g){
    int count=0;
    // For each offset of x the forbidden left classes are a, a-6.
    for(int a=0;a<Q;++a){
        int right=0;
        for(int u=0;u<Q;++u) if(u!=a && u!=(a+Q-6)%Q) right|=g[u];
        for(int b=0;b<Q;++b){
            const int banned=(1<<b)|(1<<((b+12)%Q));
            if(!(right&~banned)) ++count;
        }
    }
    return count;
}
int main(int argc,char** argv){
    const int L=argc==2?stoi(argv[1]):234;
    if(L<1 || L>P) return 1;
    vector<int> anchors; array<bool,P> pairOK{};
    for(int x=0;x<P;++x){
        if(gcd(x,P)==1 && gcd(x+6,P)==1) anchors.push_back(x);
        pairOK[x]=gcd(x,P)==1 && gcd(x+12,P)==1;
    }
    long long matched=0, rescued=0, vulnerable=0, empty=0;
    for(int n=0;n<P/2;++n){
        vector<Candidate> pts;
        for(int k=0;k<2;++k) for(int x:anchors){
            int at=x+k*P;
            if(at>=P+L) break;
            int mask=0;
            for(int j=0;j<4;++j)
                if(pairOK[(2*n+2*P-x-6*j)%P]) mask|=1<<((at+6*j)%Q);
            if(mask) pts.push_back({at,mask});
        }
        size_t lo=0,hi=0;
        for(int s=0;s<P;){
            while(lo<pts.size() && pts[lo].x<s) ++lo;
            while(hi<pts.size() && pts[hi].x<s+L) ++hi;
            int end=P;
            if(lo<pts.size()) end=min(end,pts[lo].x+1);
            if(hi<pts.size()) end=min(end,pts[hi].x-L+1);
            assert(end>s);
            Graph g{};
            for(size_t i=lo;i<hi;++i) g[pts[i].x%Q]|=pts[i].rights;
            int width=end-s;
            if(five(g)) matched+=width;
            else {
                int blocked=blockedLifts(g);
                if(blocked) vulnerable+=width; else rescued+=width;
                empty+=1LL*width*blocked;
            }
            s=end;
        }
    }
    cout<<"five, no five but all lifts pass, some lifts fail, total empty lifts\n"
        <<matched<<' '<<rescued<<' '<<vulnerable<<' '<<empty<<'\n';
    assert(matched+rescued+vulnerable==1LL*P*(P/2));
}
