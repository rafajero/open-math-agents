// g++ -std=c++20 -O3 -fopenmp spacing.cpp -o spacing
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
struct Edge {unsigned left,right;};
bool apart(Edge e,Edge f){return !(e.left&f.left) && !(e.right&f.right);}
bool triple(const vector<Edge>& edges,int first,int end){
    for(int i=first;i<end;++i)for(int j=i+1;j<end;++j)if(apart(edges[i],edges[j]))
        for(int k=j+1;k<end;++k)if(apart(edges[i],edges[k]) && apart(edges[j],edges[k]))return true;
    return false;
}
bool coverable(const vector<Edge>& es,int lo,int hi,int q){
    for(int a=0;a<q;++a){
        unsigned options=(1u<<q)-1;
        for(int i=lo;i<hi && options;++i)if(!(es[i].left&(1u<<a)))options &= es[i].right;
        if(options)return true;
    }
    return false;
}
struct Stats{int peak=0,where=0;long long larger=0,noTriple=0;};
Stats analyze(int P,int n,int d,int q,const vector<int>& anchors,const vector<int>& branches,const vector<Edge>& residues){
    vector<int> pos,idx;
    vector<Edge> es;
    auto append=[&](int x){
        int mask=branches[P+2*n-x%P];if(!mask)return;
        pos.push_back(x);idx.push_back(es.size());
        for(int j=0;j<4;++j)if(mask&(1<<j))es.push_back(residues[4*(x%q)+j]);
    };
    for(int x:anchors)append(x);
    int orig=pos.size();assert(orig);
    for(int i=0;pos.back()<P+d;++i)append(pos[i%orig]+(i/orig+1)*P);
    vector<pair<int,int>> bad;
    Stats result;
    int lo=0,hi=0,core=0;
    for(int s=0;s<P;){
        int stop=min(s+d/3,P);
        while(pos[hi]<s+d)++hi;
        while(pos[core]<stop-1)++core;
        if(triple(es,idx[core],idx[hi])){s=stop;continue;}
        while(s<stop){
            while(pos[lo]<s)++lo;
            while(pos[hi]<s+d)++hi;
            int next=min({stop,pos[lo]+1,pos[hi]-d+1});
            if(!triple(es,idx[lo],idx[hi])){
                result.noTriple+=next-s;
                if(!coverable(es,idx[lo],idx[hi],q))result.larger+=next-s;
                if(!bad.empty() && bad.back().second==s)bad.back().second=next;
                else bad.emplace_back(s,next);
            }
            s=next;
        }
    }
    assert(result.noTriple<P);
    for(auto [a,b]:bad){
        if(b==P && bad.front().first==0)b+=bad.front().second;
        if(b-a>result.peak){result.peak=b-a;result.where=a;}
    }
    return result;
}
void scan(int P,int d,int q){
    vector<int> anchors,branches(2*P);vector<Edge> residues;
    for(int u=0;u<q;++u)for(int j=0;j<4;++j){
        int v=u+6*j;
        residues.push_back({(1u<<u)|(1u<<((u+6)%q)),(1u<<(v%q))|(1u<<((v+12)%q))});
    }
    for(int x=0;x<P;++x){
        if(gcd(x,P)==1 && gcd(x+6,P)==1)anchors.push_back(x);
        int m=0;for(int j=0;j<4;++j)if(gcd(x-6*j,P)==1 && gcd(x-6*j+12,P)==1)m|=1<<j;
        branches[x]=branches[P+x]=m;
    }
    int peak=-1,target=0,start=0,reps=0,need=0;long long total=0;
    int t=P/2,delta=P/6;if(delta%3==1)delta=t-delta;
    #pragma omp parallel for schedule(dynamic,64)
    for(int n=0;n<t;++n){
        int m=n%3==2?(n+delta)%t:(n+t-delta)%t;
        if(n>(t-n)%t || (n%3 && (n>m || n>(t-m)%t)))continue;
        auto r=analyze(P,n,d,q,anchors,branches,residues);
        #pragma omp critical
        {
            ++reps;need+=r.larger>0;total+=r.larger;
            if(r.larger)fprintf(stderr,"%d,%d,%lld\n",P,n,r.larger);
            if(r.peak>peak || (r.peak==peak && n<target)){peak=r.peak;target=n;start=r.where;}
        }
    }
    printf("P=%d d=%d q=%d reps=%d missingRun=%d n=%d start=%d largerTargets=%d largerStarts=%lld\n",P,d,q,reps,peak,target,start,need,total);fflush(stdout);
}
int main(){scan(2310,210,13);scan(30030,390,17);scan(510510,624,19);}
