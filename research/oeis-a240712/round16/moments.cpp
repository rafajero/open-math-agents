// Exact convolution of prime-pair indicators; output per-index witness weights for n<=10^6.
// g++ -O3 -std=c++20 moments.cpp -o moments && ./moments > /tmp/weights.bin
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
constexpr int mod=998244353, N=1000000;
int power(int a,int n){long long r=1;for(;n;n/=2,a=(long long)a*a%mod)if(n%2)r=r*a%mod;return r;}
void transform(vector<int>& a,bool inverse){
    int n=a.size();
    for(int i=1,j=0;i<n;++i){
        int bit=n/2;while(j&bit){j^=bit;bit/=2;}j^=bit;if(i<j)swap(a[i],a[j]);
    }
    for(int len=2;len<=n;len*=2){
        int step=power(3,(mod-1)/len);if(inverse)step=power(step,mod-2);
        for(int i=0;i<n;i+=len){long long w=1;for(int j=0;j<len/2;++j){
            int u=a[i+j],v=w*a[i+j+len/2]%mod;
            a[i+j]=(u+v)%mod;a[i+j+len/2]=(u-v+mod)%mod;w=w*step%mod;
        }}
    }
    if(inverse){int scale=power(n,mod-2);for(auto& x:a)x=(long long)x*scale%mod;}
}
int main(){
    int size=1;while(size<2*N+1)size*=2;
    vector<bool> prime(2*N+14,true);prime[0]=prime[1]=false;
    for(int p=2;p*p<(int)prime.size();++p)if(prime[p])
        for(int v=p*p;v<(int)prime.size();v+=p)prime[v]=false;
    vector<int>a(size),b(size),c(size);
    for(int i=0;i<N;++i){int x=2*i+1;a[i]=prime[x]&&prime[x+6];b[i]=prime[x]&&prime[x+12];}
    transform(a,false);transform(b,false);
    for(int i=0;i<size;++i){
        c[i]=(long long)a[i]*b[i]%mod;
        a[i]=(long long)a[i]*a[i]%mod;b[i]=(long long)b[i]*b[i]%mod;
    }
    transform(a,true);transform(b,true);transform(c,true);
    for(int n=0;n<=N;++n){
        int32_t w[3]={};
        for(int j=0;j<4;++j){int idx=n-1-3*j;if(idx>=0)w[2]+=c[idx];}
        for(int j=0;j<3;++j){
            if(n-1-3*j>=0)w[0]+=a[n-1-3*j];
            if(n-1-6*j>=0)w[1]+=b[n-1-6*j];
        }
        fwrite(w,sizeof(w),1,stdout);
    }
}
