// Enumerate all exceptional single primes and test the subwindow bounds.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using Mask=uint64_t;
struct Edge {int u,v;};
struct Segment {int lo,hi; Mask set;}; // half-open interval of window starts
struct Peak {int length=0,n=0,start=0;};
void record(Peak& p,int len,int n,int s){
    if(len>p.length || (len==p.length && make_pair(n,s)<make_pair(p.n,p.start))) p={len,n,s};
}
struct Wheel {
    int P,B; vector<int> primes,anchors; vector<unsigned char> branches;vector<Mask> divides;
    Mask all;
    Wheel(int period,int width):P(period),B(width),branches(2*P),divides(B+31){
        for(int q=3;2*q<=B+29;q+=2){
            bool prime=true;for(int k=2;k*k<=q;++k) if(q%k==0)prime=false;
            if(prime && P%q)primes.push_back(q);
        }
        assert(primes.size()<64);all=(Mask(1)<<primes.size())-1;
        divides[0]=all;
        for(size_t k=0;k<primes.size();++k)
            for(int d=primes[k];d<(int)divides.size();d+=primes[k])divides[d]|=Mask(1)<<k;
        for(int x=0;x<P;++x){
            if(gcd(x,P)==1&&gcd(x+6,P)==1)anchors.push_back(x);
            int m=0;for(int j=0;j<4;++j)if(gcd(x-6*j,P)==1 && gcd(x-6*j+12,P)==1)m|=1<<j;
            branches[x]=branches[P+x]=m;
        }
    }
    Mask conflict(Edge e,Edge f) const {
        int l=abs(e.u-f.u),r=abs(e.v-f.v);
        return divides[l]|divides[l+6]|divides[abs(l-6)]|
               divides[r]|divides[r+12]|divides[abs(r-12)];
    }
    // Three edges need at least two covered on the same side. Retain a
    // prime only if two can share the same parameter on some side.
    Mask filter(const vector<Edge>& e,int lo,int hi,Mask m)const{
        for(int z=lo;z+2<hi && m;z+=3){
            m &= conflict(e[z],e[z+1])|conflict(e[z],e[z+2])|conflict(e[z+1],e[z+2]);
        }
        if(m && hi-lo>=6){
            int step=(hi-lo)/3;
            for(int z=lo;z<lo+step && m;++z)
                m &= conflict(e[z],e[z+step])|conflict(e[z],e[z+2*step])|conflict(e[z+step],e[z+2*step]);
        }
        return m;
    }
    // Check four possible parameter lines imposed by the first edge.
    bool cover(const vector<Edge>& e,int lo,int hi,int q) const {
        if(lo==hi)return true;
        for(int line=0;line<4;++line){
            bool left=line<2;
            int d=left?6:12, other=left?12:6;
            int a=(left?e[lo].u:e[lo].v)+(line%2)*d;
            int b=0,opts=-1;
            for(int i=lo;i<hi;++i){
                int l=left?e[i].u:e[i].v, r=left?e[i].v:e[i].u;
                if((a-l)%q==0 || (a-l-d)%q==0)continue;
                if(opts<0){b=r;opts=3;continue;}
                int diff=b-r;
                if(diff%q){if((diff-other)%q)opts&=~1;if((diff+other)%q)opts&=~2;}
                if(!opts)break;
            }
            if(opts)return true;
        }
        return false;
    }
};
struct Results {array<Peak,64> sharp{},run{};Peak pairBound;long long segments=0;};
Results analyze(const Wheel& w,int n){
    vector<int> pos,idx;vector<Edge> edges;vector<Segment> bad;
    auto append=[&](int x){
        int m=w.branches[w.P+2*n-x%w.P];if(!m)return;
        pos.push_back(x);idx.push_back(edges.size());
        for(int j=0;j<4;++j)if(m&(1<<j))edges.push_back({x,x+6*j});
    };
    for(int x:w.anchors)append(x);
    int orig=pos.size();assert(orig);
    auto ensure=[&](int i){while((int)pos.size()<=i)append(pos[pos.size()-orig]+w.P);};
    for(int i=0;i<orig && pos[i]<w.B+500;++i)append(pos[i]+w.P);
    Results res;int lo=0,hi=0,core=0;
    for(int s=0;s<w.P;){
        int end=min(s+max(20,w.B/4),w.P);
        while(pos[lo]<s)++lo;
        while(pos[hi]<s+w.B)++hi;
        core=max(lo,core);while(pos[core]<end-1)++core;
        Mask group=w.filter(edges,idx[core],idx[hi],w.all);
        if(!group){s=end;continue;}
        while(s<end){
            while(pos[lo]<s)++lo;
            while(pos[hi]<s+w.B)++hi;
            int stop=min({end,pos[lo]+1,pos[hi]-w.B+1});
            Mask remaining=w.filter(edges,idx[lo],idx[hi],group),valid=0;
            while(remaining){
                int k=countr_zero(remaining);remaining&=remaining-1;
                if(w.cover(edges,idx[lo],idx[hi],w.primes[k]))valid|=Mask(1)<<k;
            }
            if(valid){
                if(!bad.empty() && bad.back().hi==s && bad.back().set==valid)bad.back().hi=stop;
                else bad.push_back({s,stop,valid});
                // Earliest start in a constant-edge window gives longest extension.
                for(Mask mask=valid;mask;mask&=mask-1){
                    int k=countr_zero(mask),j=hi;
                    for(;;++j){ensure(j+1);if(!w.cover(edges,idx[lo],idx[j+1],w.primes[k]))break;}
                    record(res.sharp[k],pos[j]-s+1,n,s);
                }
            }
            s=stop;
        }
    }
    res.segments=bad.size();if(bad.empty())return res;
    if(getenv("SPECTRA")){
        for(auto [a,b,m]:bad){
            #pragma omp critical(spectra_output)
            {
                fprintf(stderr,"%d,%d,%d,%d",w.P,n,a,b);
                for(Mask v=m;v;v&=v-1)fprintf(stderr,",%d",w.primes[countr_zero(v)]);
                fputc('\n',stderr);
            }
        }
    }
    int pieces=bad.size();
    for(int i=0;i<pieces;++i)bad.push_back({bad[i].lo+w.P,bad[i].hi+w.P,bad[i].set});
    array<int,64> until{},start{};until.fill(-1);
    for(int i=0;i<2*pieces;++i){
        auto [a,b,m]=bad[i];
        for(Mask bits=m;bits;bits&=bits-1){
            int k=countr_zero(bits);if(until[k]!=a)start[k]=a;until[k]=b;
            assert(b-start[k]<w.P);
            record(res.run[k],b-start[k],n,start[k]%w.P);
        }
        // A run is uncertified by the two-window test iff all its
        // nonempty spectra pairwise intersect. An empty spectrum certifies by itself.
        if(i>=pieces)continue;
        vector<Mask> seen{m};int j=i+1;
        while(j<i+pieces && bad[j].lo==bad[j-1].hi){
            Mask x=bad[j].set;
            if(any_of(seen.begin(),seen.end(),[x](Mask y){return !(x&y);}))break;
            seen.push_back(x);++j;
        }
        record(res.pairBound,bad[j-1].hi-a,n,a);
    }
    return res;
}
int main(int argc,char**argv){
    if(argc<3)return 1;
    Wheel w(atoi(argv[1]),atoi(argv[2]));Results r;
    int stop=argc>3?atoi(argv[3]):w.P/2;
    #pragma omp parallel for schedule(dynamic,16)
    for(int n=0;n<stop;++n){
        // The old target orbits from round 9 preserve the spectrum of each
        // window by translation/reflection, including pairwise disjointness.
        int t=w.P/2,d=w.P/6;
        if(d%3==1)d=t-d;
        int m=n%3==2?(n+d)%t:(n+t-d)%t;
        if(n>(t-n)%t || (n%3 && (n>m || n>(t-m)%t)))continue;
        auto a=analyze(w,n);
        #pragma omp critical
        {
            for(size_t k=0;k<w.primes.size();++k){
                for(auto p:{make_pair(&r.run[k],a.run[k]),make_pair(&r.sharp[k],a.sharp[k])})
                    record(*p.first,p.second.length,p.second.n,p.second.start);
            }
            record(r.pairBound,a.pairBound.length,a.pairBound.n,a.pairBound.start);
            r.segments+=a.segments;
        }
    }
    printf("segments %lld; two-window length %d at n %d start %d\n",r.segments,w.B+r.pairBound.length,r.pairBound.n,r.pairBound.start);
    printf("q sharp single_prime_bound n start\n");
    for(size_t k=0;k<w.primes.size();++k)
        if(r.sharp[k].length)printf("%d %d %d %d %d\n",w.primes[k],r.sharp[k].length,w.B+r.run[k].length,r.sharp[k].n,r.sharp[k].start);
}
