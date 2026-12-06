// g++ -O3 -std=c++20 -fopenmp gaps.cpp -o gaps
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
struct Shape { array<int,3> u,j; };
struct Test { vector<char> right; };
struct Anchor { int x; unsigned mask; };
struct Peak {int gap=-1,n=0,x=0;};
void scan(int p,const vector<Shape>& shapes){
    vector<Test> tests(shapes.size());
    vector<unsigned> left(p);
    for(size_t i=0;i<shapes.size();++i){
        auto [u,j]=shapes[i];auto& right=tests[i].right;right.resize(2*p);
        for(int x=0;x<p;++x){
            bool l=true,r=true;
            for(int k=0;k<3;++k){
                int v=u[k]+6*j[k];
                l=l && gcd(x+u[k],p)==1 && gcd(x+u[k]+6,p)==1;
                r=r && gcd(x-v,p)==1 && gcd(x-v+12,p)==1;
            }
            if(l)left[x]|=1u<<i;
            right[x]=right[x+p]=r;
        }
    }
    vector<Anchor> anchors;
    for(int x=0;x<p;++x)if(left[x])anchors.push_back({x,left[x]});
    array<Peak,3> best;
    #pragma omp parallel for schedule(dynamic,64)
    for(int n=0;n<p/2;++n){
        array<int,3> first{-1,-1,-1},last{-1,-1,-1};array<Peak,3> local;
        auto record=[&](int mode,int x){
            if(last[mode]<0)first[mode]=x;
            else if(x-last[mode]>local[mode].gap)local[mode]={x-last[mode],n,last[mode]};
            last[mode]=x;
        };
        for(auto [x,bits]:anchors){
            unsigned good=0;
            for(auto b=bits;b;b&=b-1){
                int i=__builtin_ctz(b);
                if(tests[i].right[p+2*n-x])good|=1u<<i;
            }
            if(good&1)record(0,x);
            if(good&3)record(1,x);
            if(good)record(2,x);
        }
        for(int m=0;m<3;++m){assert(first[m]>=0);record(m,first[m]+p);}
        #pragma omp critical
        for(int m=0;m<3;++m)if(local[m].gap>best[m].gap || (local[m].gap==best[m].gap && n<best[m].n))best[m]=local[m];
    }
    for(int m=0;m<3;++m)printf("%d %d %d %d %d\n",p,m,best[m].gap,best[m].n,best[m].x);
    fflush(stdout);
}
int main(){
    vector<Shape> shapes={{{0,30,90},{3,3,0}},{{0,60,90},{3,0,0}},
                         {{0,42,90},{2,0,1}},{{0,48,90},{2,3,1}},
                         {{0,24,60},{0,1,0}},{{0,36,60},{3,2,3}},
                         {{0,24,66},{0,3,1}},{{0,42,66},{2,0,3}}};
    for(int p:{2310,30030,510510})scan(p,shapes);
}
