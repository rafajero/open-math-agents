// Direct tests of two prescribed pairs. Modulus 0 means integer coordinates.
// Compile: g++ -std=c++20 -O3 -march=native -fopenmp cover.cpp -o cover
// Run: ./cover OLD_PERIOD OLD_SHARP_LENGTH NEW_PRIME_OR_ZERO
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
struct Edge {int u,v;};
struct Coordinate {
    int q;
    int norm(int x) const {if(!q)return x; x%=q;return x<0?x+q:x;}
};
// If a cover exists, the first edge fixes one of four lines in (a,b).
bool coverable(const vector<Edge>& e,int lo,int hi,Coordinate c){
    if(lo==hi)return true;
    for(int which=0;which<4;++which){
        bool left=which<2;
        int first=left?e[lo].u:e[lo].v;
        int delta=left?6:-12;
        int p=c.norm(first+(which%2)*delta), p2=c.norm(p-delta);
        int other1=0,other2=0, options=-1;
        for(int i=lo;i<hi;++i){
            int a=left?e[i].u:e[i].v, b=left?e[i].v:e[i].u;
            if(a==p||a==p2)continue;
            int d=left?-12:6;
            if(options==-1){other1=b;other2=c.norm(b+d);options=3;}
            else{
                int b2=c.norm(b+d);
                if(b!=other1 && b2!=other1) options&=~1;
                if(b!=other2 && b2!=other2) options&=~2;
                if(!options)break;
            }
        }
        if(options!=0)return true;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    const int P=atoi(argv[1]), L=atoi(argv[2]), q=atoi(argv[3]);
    assert(P%6==0 && (!q || gcd(P,q)==1));
    Coordinate c{q};
    vector<int> anchors;vector<unsigned char> pairs(2*P);
    for(int x=0;x<P;++x){
        if(gcd(x,P)==1&&gcd(x+6,P)==1)anchors.push_back(x);
        unsigned char m=0;
        for(int j=0;j<4;++j)if(gcd(x-6*j,P)==1&&gcd(x-6*j+12,P)==1)m|=1<<j;
        pairs[x]=pairs[x+P]=m;
    }
    int global=L,gn=-1,gx=-1;
    #pragma omp parallel for schedule(dynamic,32)
    for(int n=0;n<P/2;++n){
        // Reflection alone (distinct from the larger orbit reduction in scan.cpp).
        if(n>P/4)continue;
        vector<int> x,begin;vector<Edge> edges;
        auto append=[&](int a){
            int m=pairs[P+2*n-a%P];if(!m)return;
            x.push_back(a);begin.push_back(edges.size());
            for(int j=0;j<4;++j)if(m&(1<<j))edges.push_back({c.norm(a),c.norm(a+6*j)});
        };
        for(auto a:anchors)append(a);
        int orig=x.size();
        // Two trailing periods make boundary handling identical to the interior.
        // Extend only as needed; indices and their edge offsets stay stable.
        auto ensure=[&](int idx){while((int)x.size()<=idx)append(x[x.size()-orig]+P);};
        int best=L,bx=-1;
        for(int i=0;i<orig;){
            // Every interval here starts after an old survivor. A maximal empty
            // interval must do so. Prune groups by an actual common five-matching.
            int next=lower_bound(x.begin()+i+1,x.begin()+orig,x[i]+max(12,L/3))-x.begin();
            int limit=x[i]+best;ensure(next);
            int chosenL[5],chosenR[5],count=0;
            for(int k=next;x[k]<limit;++k){
                ensure(k+1);
                for(int z=begin[k];z<begin[k+1];++z){
                    auto [u,v]=edges[z];bool ok=true;
                    for(int j=0;j<count;++j) if(u==chosenL[j]||v==chosenR[j]){ok=false;break;}
                    if(ok){chosenL[count]=u;chosenR[count]=v;++count;break;}
                }
                if(count==5)break;
            }
            if(count<5)for(int h=i;h<next;++h){
                int k=h+1;ensure(k);
                while(x[k]<x[h]+best)ensure(++k);
                if(!coverable(edges,begin[h+1],begin[k],c))continue;
                do{ensure(k+1);if(!coverable(edges,begin[h+1],begin[k+1],c))break;++k;}while(true);
                if(x[k]-x[h]>=best){best=x[k]-x[h];bx=x[h];}
            }
            i=next;
        }
        #pragma omp critical
        if(best>global || (best==global && bx>=0 && (gn<0||n<gn))){global=best;gn=n;gx=bx;}
    }
    printf("P=%d q=%d sharp=%d representative n=%d left=%d\n",P,q,global,gn,gx);
}
