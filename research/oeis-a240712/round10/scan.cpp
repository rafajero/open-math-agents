// Enumerate every possible long free-branch gap and every window without a
// size-five residue matching after adjoining one prime to an old wheel.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
constexpr int P=510510,Q=19;
constexpr int threshold=564; // independently attained by lifts.py
struct Point {int x,left,right;};
struct Record {int length=0,n=0,x=0;};
struct Result {Record gap,matching; long long targets=0;};
void update(Record& r,int d,int n,int x){
    if(d>r.length || (d==r.length && make_pair(n,x)<make_pair(r.n,r.x))) r={d,n,x};
}
using Graph=array<unsigned,Q>;
bool aug(int u,const Graph& graph,array<int,Q>& owner,unsigned& visited){
    for(unsigned bits=graph[u];bits;bits&=bits-1){
        int v=countr_zero(bits);
        if((visited>>v)&1) continue;
        visited|=1u<<v;
        if(owner[v]<0 || aug(owner[v],graph,owner,visited)){owner[v]=u;return true;}
    }
    return false;
}
bool five(const Graph& g){
    array<int,Q> owner; owner.fill(-1);
    int count=0;
    for(int u=0;u<Q;++u)if(g[u]){unsigned seen=0;if(aug(u,g,owner,seen)&&++count==5)return true;}
    return false;
}
int shiftIndex(int residue,int stride){
    for(int i=0;i<Q;i++) if(i*stride%Q==residue) return i;
    abort();
}
bool canonical(int n){
    const int T=P/2,D=P/6;
    int other=n%3==2?(n+D)%T:(n+T-D)%T;
    return n<= (T-n)%T && (n%3==0 || (n<=other && n<=(T-other)%T));
}
Result scan(int n,const vector<int>& anchors,const vector<unsigned char>& masks){
    Result out;out.targets=1;
    vector<Point> pts;
    auto add=[&](int x,unsigned char mask){
        unsigned right=0;
        for(int j=0;j<4;++j) if(mask&(1<<j))right|=1u<<((x+6*j)%Q);
        pts.push_back({x,x%Q,(int)right});
    };
    for(int x:anchors){auto m=masks[P+2*n-x];if(m)add(x,m);}
    size_t original=pts.size();assert(original);
    // A full extra period would work; extend lazily in the rare slow path.
    auto extend=[&](size_t i){
        while(i>=pts.size()){
            auto p=pts[pts.size()-original];
            int x=p.x+P;
            add(x,masks[P+2*n-x%P]);
        }
    };
    for(size_t i=0;i<original && pts[i].x<2*threshold+P/100;i++){
        int x=pts[i].x+P; add(x,masks[P+2*n-x%P]);
    }
    // A group of starts uses one common core (after its last left endpoint).
    // Five greedily selected disjoint edges already suffice. Exact tests follow
    // for every individual left endpoint if this pruning certificate fails.
    for(size_t i=0;i<original;){
        int left=pts[i].x;
        size_t next=i+1;
        while(next<original && pts[next].x-left<180)++next;
        unsigned ls=0,rs=0;int cnt=0;
        for(size_t k=next;pts[k].x<left+threshold;++k){
            unsigned avail=pts[k].right&~rs, bit=1u<<pts[k].left;
            if(!(ls&bit) && avail){ls|=bit;rs|=avail&-avail;if(++cnt==5)break;}
        }
        if(cnt<5)for(size_t h=i;h<next;++h){
            Graph graph{};size_t k=h+1;
            for(;pts[k].x<pts[h].x+threshold;++k)graph[pts[k].left]|=pts[k].right;
            if(five(graph))continue;
            // Longest matching-free open interval immediately after this anchor.
            size_t end=k;
            for(;;++end){extend(end);graph[pts[end].left]|=pts[end].right;if(five(graph))break;
                if(pts[end].x-pts[h].x>P*Q)abort();}
            update(out.matching,pts[end].x-pts[h].x,n,pts[h].x);
            Graph inner{};for(size_t t=h+1;t<k;++t)inner[pts[t].left]|=pts[t].right;
            for(int a=0;a<Q;++a){
                int a2=(a+Q-6)%Q;
                if(pts[h].left==a || pts[h].left==a2)continue;
                unsigned rem=0;for(int u=0;u<Q;++u)if(u!=a && u!=a2)rem|=inner[u];
                if(popcount(rem)>2)continue;
                for(int b=0;b<Q;++b){
                    unsigned denied=(1u<<b)|(1u<<((b+12)%Q));
                    if((rem&~denied) || !(pts[h].right&~denied))continue;
                    size_t t=k;
                    while(pts[t].left==a || pts[t].left==a2 || !(pts[t].right&~denied)){++t;extend(t);}
                    int dx=shiftIndex((Q-a)%Q,P%Q);
                    int dn=shiftIndex((b-2*n%Q+dx*(P%Q)+Q)%Q,P%Q);
                    update(out.gap,pts[t].x-pts[h].x,n+dn*(P/2),pts[h].x+dx*P);
                }
            }
        }
        i=next;
    }
    return out;
}
int main(int argc,char** argv){
    const int stop=argc==2?atoi(argv[1]):P/2;
    vector<int> anchors;
    vector<unsigned char> masks(2*P);
    auto unit=[](int x){return gcd(x,P)==1;};
    for(int x=0;x<P;++x){
        if(unit(x)&&unit(x+6))anchors.push_back(x);
        unsigned char m=0;for(int j=0;j<4;++j)if(unit(x-6*j)&&unit(x-6*j+12))m|=1<<j;
        masks[x]=masks[x+P]=m;
    }
    Result best;
    #pragma omp parallel for schedule(dynamic,32)
    for(int n=0;n<stop;++n)if(canonical(n)){
        auto r=scan(n,anchors,masks);
        #pragma omp critical
        {
            ++best.targets;
            if(r.gap.length>best.gap.length)fprintf(stderr,"gap %d at %d %d (targets %lld)\n",r.gap.length,r.gap.n,r.gap.x,best.targets);
            update(best.gap,r.gap.length,r.gap.n,r.gap.x);
            update(best.matching,r.matching.length,r.matching.n,r.matching.x);
        }
    }
    printf("representatives %lld; gap %d at n=%d x=%d; matching %d at old n=%d x=%d\n",best.targets,best.gap.length,best.gap.n,best.gap.x,best.matching.length,best.matching.n,best.matching.x);
}
